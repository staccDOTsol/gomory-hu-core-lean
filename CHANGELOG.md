# Changelog

## Unreleased

- Added the end-to-end labelled tree builder, exact work and output size certificates, and a verified four-vertex example.
- Proved the general greedy basis theorem, arbitrary-pair cut algorithm, incidence rank, independent four-corner argument, nonnegative existence and a counterexample for signed existence.
- Added a self-hosted GitHub Actions workflow and local verifier that check the complete compiled Lean inventory, exact axiom dependencies, both example outputs and the strict SHA-256 manifest.

- Proved tree existence for finite graphs with natural edge weights.
- Proved the binary minimum cut basis characterization of Gomory–Hu trees for connected graphs with ordered additive weights.
- Proved uniqueness of roots and of the tree with prescribed fundamental partitions. Added the executable root-pair algorithm, its correctness proof and an exact n−1 edge count.

## 1.0.0 - 2026-12-29

- Initial standalone zero-import Lean `v4.37.1` formalization `GomoryHuCore.lean` covering weighted edge-cut algebra (`delta(X xor Y) = delta(X) xor delta(Y)`, complement invariance, triangle inequality), unconditional submodularity and posimodularity, and the Gomory-Hu minimum-cut uncrossing equality theorem from `arXiv:2612.45294v1`.
- Added MIT `LICENSE`, `README.md` with GitHub Sponsors banner, `.github/FUNDING.yml`, and `SHA256SUMS.txt`.
