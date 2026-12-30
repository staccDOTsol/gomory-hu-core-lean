#!/usr/bin/env python3
"""Verify the standalone V3 source, compiled declarations and worked examples."""

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CORE = Path("GomoryHuCore.lean")
MANIFEST = Path("SHA256SUMS.txt")
VERSION = "4.37.1"
PIN = f"leanprover/lean4:v{VERSION}"
FLAGS = ["-j3", "-DautoImplicit=false", "-DwarningAsError=true"]
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
EXAMPLES = ("workedTree", "workedTrace")
FILES = {
    CORE.name, "lean-toolchain", "scripts/verify.py", "ci/verify.py", "ci/contract.json",
    ".github/workflows/verify.yml", ".github/FUNDING.yml", "README.md", "CHANGELOG.md",
    "LICENSE", "NEXT_STEP_RESULT_V2.md", "NEXT_STEP_RESULT_V3.md", "CI_BACKFILL_RESULT.md",
}

# Only this separate probe imports Lean. Inspect every constant owned by the
# freshly compiled module, including private names and generated theorems.
PROBE = r"""import Lean
import GomoryHuCore
open Lean
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `GomoryHuCore | throwError "missing module"
  let mut rows : Array Json := #[]
  for name in env.header.moduleData[idx.toNat]!.constNames do
    let info ← getConstInfo name
    if info.isUnsafe then throwError "unsafe declaration {name}"
    let thm ← match info with
      | .axiomInfo _ => throwError "custom axiom {name}"
      | .thmInfo _ => pure true
      | _ => pure false
    let axs ← collectAxioms name
    rows := rows.push (toJson (name.toString, thm, axs.map fun a => a.toString))
  IO.println (Json.arr rows).compress
#eval GomoryHuCore.workedTree
#eval GomoryHuCore.workedTrace
"""


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def unique(pairs):
    result = {}
    for name, value in pairs:
        require(name not in result, f"Duplicate entry: {name}")
        result[name] = value
    return result


def checksums():
    # --strict alone does not catch omitted files or duplicate entries.
    files = set()
    for directory, dirs, names in os.walk("."):
        if directory == "." and ".git" in dirs:
            dirs.remove(".git")
        for name in dirs + names:
            path = Path(directory, name)
            require(not path.is_symlink(), f"Unexpected symlink: {path}")
        for name in names:
            path = Path(directory, name)
            if path != Path(".git"):  # Git worktree metadata
                require(path.is_file(), f"Not a regular file: {path}")
                files.add(str(path))
    require(files == FILES | {str(MANIFEST)},
            f"Unexpected or missing files: {sorted(files ^ (FILES | {str(MANIFEST)}))}")

    data = MANIFEST.read_bytes()
    listed = set()
    for line in data.decode("ascii").splitlines(keepends=True):
        match = re.fullmatch(r"[0-9a-f]{64}  ([.\w/-]+)\n", line)
        require(match, f"Malformed checksum entry: {line!r}")
        path = match[1]
        require(path in FILES and path not in listed, f"Invalid or duplicate path: {path}")
        listed.add(path)
    require(listed == FILES, f"Missing checksums: {sorted(FILES - listed)}")
    sha = ["sha256sum"] if shutil.which("sha256sum") else ["shasum", "-a", "256"]
    subprocess.run([*sha, "--check", "--strict", MANIFEST], check=True)
    return data


def indexed_names(index):
    info = json.loads(index.read_bytes(), object_pairs_hook=unique)
    require(info["module"] == CORE.stem and info["directImports"] == [],
            "Expected a standalone GomoryHuCore module with no direct imports")
    refs = info["references"]
    require(info["version"] == 6 and refs and len(refs) % 2 == 0,
            "Unexpected Lean source index format")
    names = set(info["decls"])
    for key, data in zip(refs[::2], refs[1::2]):
        if key[:2] == [0, CORE.stem] and data["definition"] is not None:
            names.add(key[2])
    return names


def compare(kind, actual, expected):
    require(isinstance(expected, dict) and expected, f"Empty or invalid {kind} contract")
    require(actual.keys() == expected.keys(),
            f"{kind} inventory mismatch: missing {sorted(expected.keys() - actual.keys())}, "
            f"unexpected {sorted(actual.keys() - expected.keys())}")
    for name, axioms in actual.items():
        wanted = expected[name]
        require(isinstance(wanted, list) and len(wanted) == len(set(wanted))
                and set(wanted) <= STANDARD, f"Invalid axiom contract for {name}: {wanted}")
        require(sorted(axioms) == sorted(wanted),
                f"{name}: expected axioms {wanted}, observed {axioms}")


def audit(output, indexed, contract):
    # The first line is the Lean probe's JSON. The rest must be exactly
    # the two #eval results in order, including the terminating newlines.
    raw, _, evaluations = output.partition(b"\n")
    rows = unique(json.loads(raw))
    proofs, others = {}, {}
    for name, (is_theorem, axioms) in rows.items():
        (proofs if is_theorem else others)[name] = axioms
    compare("theorem", proofs, contract["proofs"][CORE.name])
    compare("non-theorem", others, contract["other_declarations"])
    require(indexed <= rows.keys(), f"Uncompiled indexed names: {sorted(indexed - rows.keys())}")
    require(len(indexed) == contract["indexed_count"], f"Unexpected index size: {len(indexed)}")
    used = {ax for _, axioms in rows.values() for ax in axioms}
    require(used == STANDARD, f"Unexpected axiom union: {sorted(used)}")
    print(f"{len(proofs)} theorems, {len(others)} other declarations, "
          f"{len(indexed)} indexed names. Exact axiom sets matched. Union: {sorted(used)}")

    expected = contract["evaluations"]
    require(expected.keys() == set(EXAMPLES), "Expected workedTree and workedTrace")
    lines = evaluations.splitlines(keepends=True)
    require(len(lines) == len(EXAMPLES), f"Unexpected #eval count: {len(lines)}")
    for name, line in zip(EXAMPLES, lines):
        require(line == (expected[name] + "\n").encode(), f"Unexpected {name}: {line!r}")
        print(f"{name} = {line.decode().rstrip()}")
    digest = hashlib.sha256(evaluations).hexdigest()
    require(digest == contract["evaluations_sha256"], f"Unexpected #eval SHA-256: {digest}")


def verify(build):
    require(Path("lean-toolchain").read_bytes() == (PIN + "\n").encode(), "Wrong Lean pin")
    contract = json.loads(Path("ci/contract.json").read_bytes(), object_pairs_hook=unique)
    require(contract.keys() == {"proofs", "other_declarations", "indexed_count", "source_sha256",
                                "evaluations", "evaluations_sha256"}
            and contract["proofs"].keys() == {CORE.name}, "Unexpected contract schema")
    source = CORE.read_bytes()
    forbidden = re.search(rb"\b(?:sorry|sorryAx|admit|native_decide|unsafe|partial|extern|"
                          rb"implemented_by|set_option)\b|^\s*(?:import|axiom)\b", source, re.M)
    require(not forbidden, f"Disallowed source syntax: {forbidden}")
    require(hashlib.sha256(source).hexdigest() == contract["source_sha256"],
            "Lean source differs from the reviewed V3 contract")
    (build / CORE).write_bytes(source)

    env = dict(os.environ, LEAN_PATH=str(build), ELAN_TOOLCHAIN=PIN, TMPDIR=str(build))

    def lean(*args, stdin=None):
        run = subprocess.run(["lean", *args], cwd=build, env=env, input=stdin,
                             capture_output=True, timeout=600)
        require(run.returncode == 0 and not run.stderr,
                f"Lean exited {run.returncode}: {(run.stdout + run.stderr).decode(errors='replace')}")
        return run.stdout

    version = lean("--short-version").decode().strip()
    require(version == VERSION, f"Unexpected Lean version: {version}")
    print(f"Lean {version} {' '.join(FLAGS)}", flush=True)
    index = CORE.with_suffix(".ilean")
    log = lean(*FLAGS, "-i", index, "-o", CORE.with_suffix(".olean"), CORE)
    require(not log, f"Unexpected Lean output: {log!r}")
    indexed = indexed_names(build / index)
    audit(lean(*FLAGS, "--stdin", stdin=PROBE.encode()), indexed, contract)
    size = sum(p.stat().st_size for p in build.rglob("*") if p.is_file())
    require(size < 30_000_000, f"Temporary build exceeds budget: {size} bytes")
    print(f"Temporary build: {size} bytes", flush=True)


def main():
    require(len(sys.argv) == 1, "Verification takes no arguments")
    os.chdir(ROOT)
    before = checksums()
    try:
        with tempfile.TemporaryDirectory(prefix="gomory-hu-") as directory:
            verify(Path(directory))
    finally:
        require(checksums() == before, "Checksum manifest changed during verification")


if __name__ == "__main__":
    main()
