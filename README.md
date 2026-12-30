> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# gomory-hu-core-lean

Standalone, zero-import Lean `v4.37.1` proofs of Gomory–Hu tree existence, the minimum cut basis characterization and the root construction from Matt DeVos, Danielle Rogers and Alexandra Wesolek’s *A note on Gomory-Hu trees*, `arXiv:2612.45294v1` (December 28, 2026).

Author: Jarett Dunn (`@staccoverflow`). License: MIT.

## Build a labelled tree

`GomoryHuCore.buildTree V E` takes a list of vertices and a list of natural-weight edges. It finds minimum cuts, uncrosses them, joins their roots and returns `some [((u,v),capacity), …]`. Supply each vertex of the finite type exactly once. For example, use `List.finRange n` with endpoints in `Fin n`. The proof guarantees success for those inputs, including disconnected graphs, zero capacities and graphs of size zero or one.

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

`buildTree_correct` identifies the exact adjacencies and deletion components, proves the edge labels optimal and supplies a minimum cut for every distinct pair. `workedTree_eq` and `workedTrace_eq` reduce the example in the kernel. `worked_all_pairs` proves all six minima equal 5.

**Exponential search.** The oracle scores 2ⁿ shores once. With k = max(n−1,0), `buildTree_size` certifies k tree edges, k·2ⁿ row visits and k(k−1)/2 tests against earlier cuts. This executable is suited to small graphs. The tests include cuts that already nest.

## Paper coverage

The [V3 report](NEXT_STEP_RESULT_V3.md) maps all five theorems and both lemmas to Lean. It includes the arbitrary-subspace greedy theorem, the arbitrary-pair cut algorithm and the independent four-corner proof. The existence result `gomory_hu_nonnegative` assumes nonnegative edge weights. `signed_counterexample` proves that the unrestricted reading of Theorem 1.1 fails on the complete graph with four vertices and all weights −1. The characterization below allows signed weights.

## Prescribed partitions and reconstruction

**Which lists of cuts come from a Gomory–Hu tree?** For a connected graph on n vertices, `GomoryHuCore.ghmceq_set` proves Theorem 1.2. A list of n−1 shores gives exactly the fundamental partitions of such a tree if and only if its cuts form an uncrossed minimum basis. A basis represents every graph cut as the XOR of a unique subset, tested on the actual graph edges. The cost comparison includes crossing bases.

`GomoryHuCore.rootPairs V L` executes the final algorithm of the paper. Given a vertex list and a list of Boolean shores, it searches for the two roots of each cut and returns an optional list of ordered edges. `rootPairs_correct` proves success on an uncrossed minimum basis, the exact n−1 count, recovery of the input shores in order, and uniqueness of the tree **for those partitions**. The input basis is supplied to this algorithm. It does not compute or validate minimum bases.

These results use `WeightOrder` for the required order and addition laws. The file provides `Int` and `Nat` instances. See [the V2 report](NEXT_STEP_RESULT_V2.md) for the statements, proof and scope.

## Existence with natural weights

`GomoryHuCore.gomory_hu` takes an edge list and a list containing every vertex. It proves that a single tree on those vertices supplies a minimum cut for **every distinct pair**. Each tree edge also gives a minimum cut for its own endpoints. The graph may be disconnected and may have loops, repeated edges and zero weights.

The proof picks a cheapest cut that separates some unresolved pair, then uncrosses it against all earlier cuts. This choice certifies every newly separated pair at once. The tree joins vertices separated by exactly one chosen cut. Lean proves connectivity, the bridge property for each edge, and the identification of each fundamental side with the vertices reachable after deleting that edge.

The file also proves the following results using only Lean’s implicit prelude.

- Cut-space homomorphism `inCut_symm` (`delta(X xor Y) = delta(X) xor delta(Y)`) and complement invariance (`inCut_compl`, `cutWeight_compl`).
- Single-edge and global **submodularity** (`edge_submodular`, `cutWeight_submodular`), **posimodularity** (`edge_posimodular`, `cutWeight_posimodular`), and **triangle inequality** (`edge_symm_le`, `cutWeight_symm_le`) over arbitrary edge lists `E` with natural-number weights.
- Gomory-Hu minimum-cut uncrossing equality (`inter_union_separate`, `min_cut_uncross_eq`) and a zero-axiom 4-vertex weighted graph witness (`example_uncrossed_cut_weights`).

The existence proof is classical. The executable root search uses no axioms.

## Verify locally

Run from the repository root with Python 3.9+, Lean 4.37.1 on `PATH` and either `sha256sum` or `shasum`.

```sh
python3 -I -B scripts/verify.py
```

The [self-hosted workflow](.github/workflows/verify.yml) runs the same command. The gate checks the complete SHA-256 manifest before and after a fresh build with `-DautoImplicit=false -DwarningAsError=true`. It verifies zero direct imports and compares every compiled declaration against the [V3 contract](ci/contract.json), including private and generated names. Each transitive axiom set must match exactly, including empty sets. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The gate also checks the two example outputs above, including their order and combined SHA-256. See the [local backfill report](CI_BACKFILL_RESULT.md) for counts and verification scope.
