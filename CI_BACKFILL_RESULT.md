# V3 CI backfill · 2026-12-30

**Local gate passed.** Both entry points exited 0 with Lean 4.37.1 on macOS arm64. The strict manifest covered all 13 files, including this report, and passed before and after each build.

```sh
sha256sum --check --strict SHA256SUMS.txt
python3 -I -B scripts/verify.py
python3 -I -B ci/verify.py
sha256sum --check --strict SHA256SUMS.txt
```

Each run started with an empty temporary directory. The largest observed total was **6,311,463 bytes** against a 30,000,000-byte limit. The source copy used 145,518 bytes, the Lean index 302,337 and the compiled module 5,863,608. Both runs left the directory empty.

## Proof and execution checks

The local V3 source is unchanged. Its SHA-256 is `5299c2ef606e4fbab7115ab2a2fc8c19c42ff8806aee0b484fc1767fb33a17b3`.

[The verifier](scripts/verify.py) builds the standalone source with Lean 4.37.1, `-DautoImplicit=false` and `-DwarningAsError=true`. The source index has zero direct imports. A separate Lean probe reads the fresh module’s own constants and calls `collectAxioms` on each. [The contract](ci/contract.json) pins exact names and dependency sets for **309 compiled theorems** and **234 other declarations**. The theorem inventory includes the 168 explicit theorems (104 public and 64 private), both weight instances, proof fields and compiler-generated theorems. An independent `#print axioms` check matched all 301 names in the V3 source index.

| Exact transitive axiom set | Compiled theorems |
| --- | ---: |
| None | 110 |
| `propext` | 34 |
| `Quot.sound` | 3 |
| `propext`, `Quot.sound` | 20 |
| `propext`, `Classical.choice`, `Quot.sound` | 142 |

`workedTree` returned three edges of weight 5. `workedTrace` reported 48 score rows and 3 earlier-cut tests. The gate compares the two complete output lines in order, including the final newlines. Their combined SHA-256 is `3ce8529f395a203a9788cba89b0fc5898b4e450097e475a9901fad00c90d357d`.

Negative checks rejected missing private and generated theorems, an extra name, a changed standard axiom subset, disallowed and duplicate axioms, duplicate JSON keys, omitted or extra output, a changed trace count and extra CLI arguments.

On a separate local copy, the gate rejected a missing checksum, a duplicate entry, a malformed line, an unlisted file and a changed file. Reordering valid checksums during a real build also caused the post-run check to fail.

## Workflow scope

[verify.yml](.github/workflows/verify.yml) targets `self-hosted` with `contents: read`, a commit-pinned checkout and `persist-credentials: false`. Its setup step selected Lean 4.37.1 from `PATH` locally and skipped `apt-get`. A hardened runner needs Lean or elan preinstalled. The package-install fallback was not exercised.

Local verification only. No external push, runner onboarding, repository policy change or GitHub Actions run was performed. Hosted success and annotation counts remain unverified.
