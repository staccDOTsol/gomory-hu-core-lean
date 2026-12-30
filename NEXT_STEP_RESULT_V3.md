# V3 · From graph edges to a certified Gomory–Hu tree

**Five theorems and two lemmas checked.** The local source of DeVos, Rogers and Wesolek, *A note on Gomory-Hu trees*, arXiv:2612.45294v1, contains no corollary or remark statements. One qualification matters. Theorem 1.1 needs the nonnegative setting of the abstract. Lean proves the result in that setting and disproves the unrestricted signed reading.

[The standalone Lean file](GomoryHuCore.lean) now builds a labelled tree from a finite vertex enumeration and weighted edges alone. The four-vertex example returns **three edges, all labelled 5**. Every distinct pair has minimum cut value 5.

## Run the example

Use Lean 4.37.1 from either synchronized directory.

```sh
{
  cat GomoryHuCore.lean
  echo 'open GomoryHuCore'
  echo '#eval buildTree (List.finRange 4) workedEdges'
  echo '#eval workedTrace'
} | elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false -DwarningAsError=true --stdin
```

```text
some [((3, 2), 5), ((2, 0), 5), ((1, 0), 5)]
some (48, 3, [(2, 3, [3]), (0, 2, [2, 3]), (0, 1, [1])])
```

[The input](GomoryHuCore.lean#L3107) has edges 0–1, 1–2, 2–3, 3–0 and 0–2 with weights 3, 2, 3, 2 and 1. The endpoints live in `Fin 4`. The theorem `workedEdges_eq` identifies the graph with V2's `exEdges` after conversion of vertex labels. V2's three example shores established cut weights only. V3 searches for the minimum cuts.

| Selection order | Unresolved pair | Chosen shore | Returned edge | Crossing weights |
| --- | --- | --- | --- | --- |
| 1 | 0, 1 | {1} | 1–0 | 3 + 2 = 5 |
| 2 | 0, 2 | {2, 3} | 2–0 | 2 + 2 + 1 = 5 |
| 3 | 2, 3 | {3} | 3–2 | 3 + 2 = 5 |

Storage is newest first. [`workedTree_eq` and `workedTrace_eq`](GomoryHuCore.lean#L3116) check the computation by kernel reduction. `workedTree_correct` attaches the tree specification to that literal output. [`worked_all_pairs`](GomoryHuCore.lean#L3170) proves optimality against **every** Boolean shore for each distinct pair.

## What the builder guarantees

- [`buildTree V E`](GomoryHuCore.lean#L3033) accepts natural weights and decidable vertex equality. Supply a duplicate-free list containing every vertex of the type exactly once. This is a proof hypothesis. The function cannot check that a vertex of an arbitrary type was omitted. Loops, repeated edges, zero weights and disconnected graphs are allowed.
- [`buildTree_correct`](GomoryHuCore.lean#L3080) proves success, the exact edge count and `TreeOutput`. The returned pairs in either orientation are precisely the adjacencies of one connected tree with every edge a bridge. Each label is the capacity of the component obtained by deleting that edge, minimum for its endpoints. [`TreeOutput.all_pairs`](GomoryHuCore.lean#L3150) locates a minimum separator among the returned edges for each distinct pair.
- [`buildWith_certificate`](GomoryHuCore.lean#L3040) identifies the computed minimum basis with the deletion shores in output order. It works for symmetric submodular costs with `WeightOrder` and decidable comparisons. `buildGraph_correct` specializes this to nonnegative graph weights. For connected graphs, `buildGraphBasis_correct` additionally proves minimum total basis weight on the actual graph edges.
- The first unresolved ordered pair is selected from the vertex product. The oracle compares all scored shores, breaking ties by their enumeration order. The inner fold visits previous cuts oldest first. It orients each crossing using the stored witnesses, takes the intersection, then continues. Finally `rootPairs` reconstructs the endpoints and `labelEdges` attaches the cut costs.

## Exact work and size

Let n be the vertex count and k = max(n−1, 0). [`buildRounds_correct`](GomoryHuCore.lean#L2957) covers each prefix. [`buildTree_size`](GomoryHuCore.lean#L3252) binds the following counts to a successful run and its certified tree.

| Quantity | General | Example |
| --- | ---: | ---: |
| Ordered pair list, including the diagonal | n² | 16 |
| Table of scored Boolean shores, including complements | 2ⁿ | 16 |
| Minimum-cut searches and stored shores | k | 3 |
| Score rows visited across all searches | k·2ⁿ | 48 |
| Tests against earlier cuts | k(k−1)/2 | 3 |
| Labelled tree edges | k | 3 |

The score table is built once. The counters in `CutWork` charge one table length per full scan and one history length per uncrossing fold. Tests include already nested pairs. These are logical operation counts. They exclude the cost of evaluating shore functions, arithmetic, searching for unresolved pairs and roots, and runtime allocation. **The exhaustive oracle uses exponential space and work.** Use small graphs. No polynomial running-time or wall-clock bound is claimed. `empty_build` checks both zero and one vertex by reduction.

## Audit of the paper

Line references are to the supplied `main.tex` with SHA-256 `9574b9346b321fcb3abc3c62adba8cfbd44f7a9e1c8acd7522cd77dedeb1970a`. All Lean names below are in `GomoryHuCore`.

| Statement | Source lines | Lean coverage |
| --- | --- | --- |
| Theorem 1.1, existence | 92, 102, 107–117 | [`gomory_hu_nonnegative`](GomoryHuCore.lean#L3097) for nonnegative ordered weights, `gomory_hu` for natural weights, [`signed_counterexample`](GomoryHuCore.lean#L3226) for unrestricted signed weights |
| Theorem 1.2, characterization | 125–136, 315–317 | `ghmceq_set` and `ghmceq`, including signed weights |
| Lemma 1.3, roots | 202–205 | `CutBasis.unique_root` on both sides |
| Theorem 2.1, general greedy algorithm | 177–196, 237–244 | [`VectorLaws.minimum_weight_basis`](GomoryHuCore.lean#L2218), `SpanSpace.Run.minimum_weight_basis`, `progress`, `bound`, `finish` |
| Lemma 2.2, inner and outer invariants | 249–273 | `adjustSplit_correct`, [`CutRun.uncross`](GomoryHuCore.lean#L2720), `CutRun.compatible`, `CutRun.independent`, `CutRun.progress` |
| Theorem 2.3, minimum cut basis algorithm | 144–168, 278–284 | [`CutRun.correct`](GomoryHuCore.lean#L2755) for any legal pair order and ties, `buildBasis_correct` and `buildGraphBasis_correct` for execution |
| Theorem 3.1, all three parts | 295–312 | `CutBasis.unique_root`, `CutBasis.reconstruct`, `MinimumBasis.all_pairs`, `Realizes.gomory_hu` and `rootPairs_correct` |

The introductory incidence claims at lines 102 and 123 use `inCut_symm`, `same_incidence_iff`, `incidence_kernel`, `edgeBasis_iff` and `EdgeBasis.rank`. The n−1 rank proof also covers crossing bases. [`graphCutWeight_submodular`](GomoryHuCore.lean#L2558) establishes equation (1). The vector-space proof derives exchange from scalar and vector laws and identifies the allowed closed sets with subspaces. The cut proof uses direct binary pivots, allowing any unresolved pair.

Section 4, lines 319–335, gives another proof of 1.1. [`CutBasis.unique_corner`](GomoryHuCore.lean#L2251) proves its four-corner span claim. `MinimumBasis.corner_exchange` proves both cost equalities and pivots. `MinimumBasis.extend_compatible` and `MinimumBasis.uncross` iterate the argument. [`gomory_hu_by_exchange`](GomoryHuCore.lean#L2463) gives the independent existence proof for natural weights.

**Scope of the weight hypothesis.** The introduction defines weights as real and omits a sign restriction in the displayed existence statement. On the complete graph with all six weights −1, every distinct pair admits a cut of weight −4. All optimal splits are balanced. Their XOR combinations have even parity and cannot represent a singleton. Lean derives a contradiction for any candidate tree. Theorem 1.2 remains valid for signed weights. The generic theorems state their algebraic assumptions explicitly. The standalone file supplies `Nat` and `Int` instances and no concrete real-number implementation.

## Verification and reuse at the V3 milestone

This section records the original V3 audit. See the [CI backfill report](CI_BACKFILL_RESULT.md) for the current manifest and compiled theorem inventory.

```sh
python3 -I -B scripts/verify.py
```

The [workflow](.github/workflows/verify.yml) exposes `workflow_call`, push, pull request and manual triggers with read-only contents access. The [local verifier](scripts/verify.py) checks the nine entries in `SHA256SUMS.txt`, pins Lean 4.37.1, sets `autoImplicit=false` and `warningAsError=true`, and checks Lean's own index for zero direct imports. It rejects proof shortcuts, audits each indexed declaration by name with `#print axioms`, and checks both executable results exactly.

The local audit covers 301 indexed names, including private declarations, constructors, fields and instances. The file contains 168 theorems and 67 definitions. The only dependencies found were `propext`, `Classical.choice` and `Quot.sound`. The executable `buildTree` itself has no axiom dependencies. The concrete reductions `workedTree_eq` and `workedTrace_eq` use only `propext`.

Lean source SHA-256 is `5299c2ef606e4fbab7115ab2a2fc8c19c42ff8806aee0b484fc1767fb33a17b3`. The temporary Lean index measured 302,337 bytes. The local workspace stayed below the 50 MB temporary-file limit. Verification was local. No external push or hosted Actions run was performed.
