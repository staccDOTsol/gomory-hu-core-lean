# Which cuts determine a Gomory–Hu tree?

**Verified in Lean 4.37.1 on 2026-12-30.** For a connected weighted graph with n vertices, a list of n−1 shores gives exactly the fundamental partitions of a Gomory–Hu tree **if and only if** its cuts form an uncrossed minimum cut basis. The tree is unique for those partitions. A graph may have several Gomory–Hu trees with different partitions.

This is Theorem 1.2 of Matt DeVos, Danielle Rogers and Alexandra Wesolek, *A note on Gomory-Hu trees*, arXiv:2612.45294v1. The source is [GomoryHuCore.lean](GomoryHuCore.lean) in namespace `GomoryHuCore`. The equivalence and reconstruction proofs do not invoke the prior existence theorem `gomory_hu`.

## Characterization

The [set formulation](GomoryHuCore.lean#L1763) follows `main.tex` lines 123–136 and 315–317. It requires a complete, duplicate-free vertex enumeration. There is no distinctness assumption on the input shores.

```lean
theorem ghmceq_set {α R : Type} [Zero R] [Add R] [LE R] [WeightOrder R]
    {E : List (α × α)} (conn : ConnectedEdges E) (w : α × α → R)
    (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    (L : List (α → Bool)) (len : L.length = V.length - 1) :
    (∃ T : Tree α, SamePartitions T L ∧ GomoryHu (graphCutWeight E w) T) ↔
      Compatible L ∧ MinimumEdgeBasis E w L := by
  simp only [← realizes_iff_samePartitions V nd fin len, ghmceq conn w L]
```

- [`SamePartitions`](GomoryHuCore.lean#L1288) compares unordered fundamental partitions in both directions. A fundamental side is defined by reachability after deleting the edge. Removing duplicate partitions and proving the n−1 count shows that set equality forces exactly one listed representative per edge. [`ghmceq`](GomoryHuCore.lean#L1752) gives the equivalent indexed version.
- [`EdgeBasis`](GomoryHuCore.lean#L778) requires that every cut have a unique subset representation by XOR on the actual graph edges. [`edgeBasis_iff`](GomoryHuCore.lean#L806) propagates equality along walks in a connected graph. [`MinimumEdgeBasis`](GomoryHuCore.lean#L1739) compares the sum of cut weights against **all** binary cut bases, including crossing ones.
- The [exchange proof](GomoryHuCore.lean#L891) replaces a cut whose coefficient is one. In a minimum basis this gives an optimal member for each pair. In the converse direction, the endpoints of each tree edge are separated by exactly one listed cut. Exchanging against a competing basis, one such cut at a time, proves minimum total weight.

The graph theorem is polymorphic in the weight type. [`WeightOrder`](GomoryHuCore.lean#L1464) lists the order, addition and cancellation laws used in the proof. Negative weights are allowed. Concrete instances for `Int` and `Nat` are included. The file supplies no concrete real-number implementation. [`gomory_hu_iff_minimum_basis`](GomoryHuCore.lean#L1713) additionally uses the original `WEdge`, `cutWeight` and `Optimal` definitions, with bases of bipartitions.

## Construction and uniqueness

Lemma 1.3 and Theorem 3.1 correspond to `main.tex` lines 202–227 and 295–312.

| Lean result | Guarantee |
| --- | --- |
| [`CutBasis.unique_root`](GomoryHuCore.lean#L1643) | Each side has exactly one vertex in no strictly smaller family side. |
| [`CutBasis.reconstruct`](GomoryHuCore.lean#L1655) | Joining opposite roots yields a tree with exactly the prescribed deletion components. Every other realizing tree equals it. |
| [`MinimumBasis.all_pairs`](GomoryHuCore.lean#L1556) | Every minimum basis supplies a minimum cut for each distinct pair, even without nesting. |
| [`Realizes.gomory_hu`](GomoryHuCore.lean#L1680) | A tree realizing a minimum basis satisfies the all-pairs condition. |

[`rootPairs V L`](GomoryHuCore.lean#L1804) executes the paper's final algorithm. It takes a vertex list and Boolean shores, searches both sides of every cut and returns ordered edges, or `none` if a root is missing. The theorem assumes an uncrossed minimum basis as input. The function does not find or validate a minimum basis. The proof establishes the exact edge count and recovers the oriented input shores in their original order.

```lean
theorem rootPairs_correct {α R : Type} [Zero R] [Add R] [LE R] [WeightOrder R]
    {E : List (α × α)} (conn : ConnectedEdges E) {w : α × α → R}
    (V : List α) (nd : V.Nodup) (fin : ∀ v, v ∈ V)
    {L : List (α → Bool)} (hc : Compatible L) (hm : MinimumEdgeBasis E w L) :
    ∃ P, rootPairs V L = some P ∧ P.length = V.length - 1 ∧
      ∃ T : Tree α, Realizes T L ∧ GomoryHu (graphCutWeight E w) T ∧
        (∀ a b, T.adj a b ↔ (a, b) ∈ P ∨ (b, a) ∈ P) ∧
        P.map (fun e => T.side e.1 e.2) = L ∧
        (∀ e ∈ P, IsRoot L (T.side e.1 e.2) true e.1 ∧ IsRoot L (T.side e.1 e.2) false e.2) ∧
        ∀ U : Tree α, Realizes U L → U = T := by
  obtain ⟨T, h, gh⟩ := (ghmceq conn w L).mpr ⟨hc, hm⟩
  obtain ⟨P, success, sides, roots, adj⟩ := h.rootPairs V fin
  refine ⟨P, success, ?_, T, h, gh, adj, sides, roots, fun _ hu => hu.unique h⟩
  rw [← h.basis.length hc V nd fin, ← sides, List.length_map]
```

As a separate execution check, applying `rootPairs` to the three shores already used by `example_uncrossed_cut_weights` on vertices 0 through 3 returned `some [(0, 1), (3, 2), (1, 2)]`. This checks the root search only. The correctness result above is universal.

## Verification

Both local copies passed `lean -DautoImplicit=false -DwarningAsError=true` with zero errors and warnings. The source has zero explicit imports, `sorry`, `admit`, `native_decide` or custom axioms. The audit covered 93 theorems, 40 definitions and two weight instances. The 85 public theorem and definition results matched byte for byte when checked from a freshly compiled module. The workspace measured under 4 MiB with the temporary compiled module present, below the 50 MB limit.

```text
Lean (version 4.37.1, arm64-apple-darwin24.6.0, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)
'GomoryHuCore.ghmceq_set' depends on axioms: [propext, Classical.choice, Quot.sound]
'GomoryHuCore.ghmceq' depends on axioms: [propext, Classical.choice, Quot.sound]
'GomoryHuCore.CutBasis.unique_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'GomoryHuCore.CutBasis.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound]
'GomoryHuCore.Realizes.unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'GomoryHuCore.MinimumBasis.all_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'GomoryHuCore.rootPairs' does not depend on any axioms
'GomoryHuCore.rootPairs_correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'GomoryHuCore.gomory_hu' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The identical root and `repo/` Lean sources have SHA-256 `db62924264824d68ff1db0b5556fbb2e06dc0ad946f4c33816540bb742483b4d`. All work stayed local.

### Reproduce from either directory

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false -DwarningAsError=true GomoryHuCore.lean
{
  cat GomoryHuCore.lean
  awk '
    /^theorem / || /^def / { print "#print axioms GomoryHuCore." $2 }
    /^private (theorem|def) / || /^noncomputable def / { print "#print axioms GomoryHuCore." $3 }
  ' GomoryHuCore.lean
  echo '#print axioms GomoryHuCore.instWeightOrderInt'
  echo '#print axioms GomoryHuCore.instWeightOrderNat'
} | elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false -DwarningAsError=true --stdin
```
