> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# gomory-hu-core-lean

Standalone, zero-import Lean `v4.37.1` formalization of weighted edge-cut algebra, unconditional submodularity and posimodularity over arbitrary nonnegative weighted graphs, and the Gomory-Hu minimum-cut uncrossing equality theorem from:

- Matt DeVos, Danielle Rogers, and Alexandra Wesolek, *"A note on Gomory-Hu trees"*, `arXiv:2612.45294v1` (December 28, 2026).

Author: Jarett Dunn (`@staccoverflow`). License: MIT.

## Scope

This file formalizes the core cut-space algebra, submodularity, and uncrossing lemmas with zero external dependencies (`0` imports, `0` `set_option`, zero Mathlib, zero `Std`, zero `sorry`, zero `native_decide`):

- Cut-space homomorphism `inCut_symm` (`delta(X xor Y) = delta(X) xor delta(Y)`) and complement invariance (`inCut_compl`, `cutWeight_compl`).
- Single-edge and global **submodularity** (`edge_submodular`, `cutWeight_submodular`), **posimodularity** (`edge_posimodular`, `cutWeight_posimodular`), and **triangle inequality** (`edge_symm_le`, `cutWeight_symm_le`) over arbitrary nonnegative weighted graphs `E`.
- Gomory-Hu minimum-cut uncrossing equality (`inter_union_separate`, `min_cut_uncross_eq`) and a zero-axiom 4-vertex weighted graph witness (`example_uncrossed_cut_weights`).

It does not formalize the full basis-uncrossing algorithm or the equivalence between Gomory-Hu trees and uncrossed minimum cut bases.

## Theorems and Axioms

Verified with `lean -DautoImplicit=false GomoryHuCore.lean` on Lean `v4.37.1` (`0` errors, `0` warnings).

| Theorem (`GomoryHuCore.*`) | Axioms |
| --- | --- |
| `inCut_symm` | none (`0` axioms) |
| `inCut_compl` | none (`0` axioms) |
| `example_uncrossed_cut_weights` | none (`0` axioms) |
| `inter_union_separate` | `[propext]` |
| `cutWeight_compl` | `[propext, Classical.choice, Quot.sound]` |
| `edge_submodular` | `[propext, Classical.choice, Quot.sound]` |
| `edge_posimodular` | `[propext, Classical.choice, Quot.sound]` |
| `edge_symm_le` | `[propext, Classical.choice, Quot.sound]` |
| `cutWeight_submodular` | `[propext, Classical.choice, Quot.sound]` |
| `cutWeight_posimodular` | `[propext, Classical.choice, Quot.sound]` |
| `cutWeight_symm_le` | `[propext, Classical.choice, Quot.sound]` |
| `min_cut_uncross_eq` | `[propext, Classical.choice, Quot.sound]` |

## Reproduce

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false GomoryHuCore.lean
sha256sum -c SHA256SUMS.txt
```
