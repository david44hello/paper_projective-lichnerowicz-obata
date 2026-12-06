# Analytic and Geometric Obstructions for the Indefinite Projective Lichnerowicz--Obata Conjecture (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.02`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDF and LaTeX source lives on `main` and at the links below).

## Paper

- **Article:** *The projective Lichnerowicz--Obata conjecture holds in every signature*
  - Hexagon Math: https://hexagonmath.org/2612.00545
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24884424

## What is in this repository

- [lean/](lean/) — Lean 4.35.0 formalization (library `ProjectiveLO`, built on Mathlib `v4.35.0`) proving unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom Lean axioms, zero external hypotheses, and zero proof holes in `lean/ProjectiveLO/` and `lean/RegistrySolution.lean`, the **four arbitrary-dimension core analytic, spectral, algebraic, and geometric obstructions of Sections 3--5** compared in the standalone Mathlib-only Palomar challenge (`RegistryChallenge.lean`, `312` lines / `15.8` KiB) vs `RegistrySolution.lean`: Lemma 3.1 (spectral Riccati ODE lock to `t(1 - t)` on `[0, 1]`, complex `z^2 + 1` escape, trace-projector identity `tr(DP * A) = 0`, and Bézout real-eigenvector vanishing), Theorems 4.2 & 4.3 (exact Bolsinov--Matveev single-block polynomial invariant evaluation for arbitrary `k >= 2` and `χ_rem ∈ ℝ[X]` + compact-space maximum-principle elimination of every `k_1 >= 2` Jordan block), Section 5.1 (Levi-Civita ODE integration, constant equality, divided-difference exponent bounds `-2 < C < 1 - r` forcing `r = 2`, exact Gaussian curvature trapezoid remainder `F'''(ξ)/24`, and curvature blowup on `U_2`), and Section 5.2 (`r_max = 1` volume-density `C = -1` lock, canonical Jordan-block bivector commutator `[e_1 ∧ e_2, N] = -2 ε N^{k-1}` and centralizer quotient reduction, Möbius-flow eigenvalue divergence, clopen trace denominators, and Gallot--Tanno algebraic closure), together with `formalization.yaml` and `comparator.json`. Outside `RegistryChallenge.lean`, the library `ProjectiveLO.Paper.Theorems` also proves unconditionally the sharpness and all-orders VSI constructions (Theorem 1.2, Proposition 1.5, Proposition 6.1) and Lemma 2.1 / Proposition 1.4 cores, and assembles global Theorem 1.1 and Corollary 1.3 directly invoking these four engines under explicit named hypothesis structures isolating cited published theorems and the smooth pseudo-Riemannian manifold calculus bridge. Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- [comparator/](comparator/) — 14-target companion `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 14 declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
