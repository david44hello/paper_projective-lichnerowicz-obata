# Sharpness Constructions and All-Orders VSI Obstruction for the Projective Lichnerowicz--Obata Conjecture (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.01`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDF and LaTeX source lives on `main` and at the links below).

## Paper

- **Article:** *The projective Lichnerowicz--Obata conjecture holds in every signature*
  - Hexagon Math: https://hexagonmath.org/2612.00545
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24884424

## What is in this repository

- [lean/](lean/) — Lean 4.35.0 formalization (library `ProjectiveLO`, built on Mathlib `v4.35.0`) proving unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom Lean axioms, zero external hypotheses, and zero proof holes in `lean/ProjectiveLO/` and `lean/RegistrySolution.lean`, all six complete geometric and differential-algebraic Part I theorems compared in the standalone Mathlib-only Palomar challenge (`RegistryChallenge.lean`, `530` lines / `26.4` KiB) vs `RegistrySolution.lean`: Theorem 1.2 (Heisenberg nilmanifold products $M^3 \times T^{n-3}$ across every indefinite signature of dimension $n \ge 3$), Proposition 1.5 and Section 7 (complete noncompact projective flow and radial geodesic length $\pi/2$), and Proposition 6.1(1)--(3) (all-orders VSI obstruction for every real Jordan block size $k \ge 4$, concrete $C^\infty$ realization on $\Delta \neq 0$, exact $\nabla\Lambda$ with $c_1 = 0$, and full $k = 4$ Riemann/Ricci/$S=0$/Weyl nonvanishing on every open set), together with `formalization.yaml` and `comparator.json`. Outside `RegistryChallenge.lean`, the library `ProjectiveLO.Paper.Theorems` also proves unconditionally six standalone core analytic/algebraic engines of Proposition 1.4 and Sections 2--5 and assembles global Theorem 1.1 and Corollary 1.3 explicitly parameterized by named hypothesis structures isolating cited published theorems and the smooth pseudo-Riemannian manifold calculus bridge (invoking four Part II engine results directly). Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- [comparator/](comparator/) — 14-target companion `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 14 declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
