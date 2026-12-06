# Divided-Difference Rigidity and Curvature-Formula Blowup for Indefinite Projective Levi-Civita Metrics (Lean 4 Formalization)

Author: Dave Goel

This branch (`palomar/v2.05`) is the pure Apache-2.0 Lean 4 formalization and comparator snapshot for Palomar Registry submission (the full repository including the paper PDF and LaTeX source lives on `main` and at the links below).

## Paper

- **Article:** *The projective Lichnerowicz--Obata conjecture holds in every signature*
  - Hexagon Math: https://hexagonmath.org/2612.00545
  - Zenodo (all versions): https://doi.org/10.5281/zenodo.24884424

## What is in this repository

- [lean/](lean/) — Lean 4.35.0 formalization (library `ProjectiveLO`, built on Mathlib `v4.35.0`) proving unconditionally from Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero custom Lean axioms, zero external hypotheses, zero `decide`, and no proof holes in `lean/ProjectiveLO/` or `lean/RegistrySolution.lean`, the **Section 5.1 divided-difference rigidity and explicit `r_max = 2` curvature-formula blowup theorem** (`section_5_1_divided_difference_and_rmax2_blowup`) compared in the standalone Mathlib-only Palomar challenge (`RegistryChallenge.lean`) vs `RegistrySolution.lean`: Levi-Civita ODE integration `F(t) = a (1 - t)^{-C} t^{1 + r + C}`, constant equality `a_i = a_j` from bounded weighted divided differences on `U_r`, strict exponent bounds `-2 < C < 1 - r` forcing `r = 2` and `-2 < C < -1` for `r >= 2` and `a != 0` as consequences of both ordered scaling-ray endpoint-vanishing assumptions into `0` and `1`, the algebraic identity equating the explicit real-valued curvature formulas `diagMetricNegGaussCurv` and `rmax2CurvEig` (for `ρ₁ ≠ ρ₂` and `F(ρ₁), F(ρ₂) ≠ 0`, whose geometric interpretation as Gaussian curvature uses the standard coordinate formula for a smooth nondegenerate diagonal metric), the two-step Rolle trapezoid remainder `F'''(ξ)/24` (for `C³` profiles on `[ρ₁, ρ₂]`), and unboundedness of the explicit curvature formula on `U_2` (for `a != 0` and `-2 < C < -1`), together with `formalization.yaml` and `comparator.json`. Outside `RegistryChallenge.lean`, the companion 14-target library `ProjectiveLO.Paper.Theorems` also proves unconditionally the sharpness and all-orders VSI constructions (Theorem 1.2, Proposition 1.5, Proposition 6.1) and the other analytic/algebraic cores (Lemma 2.1, Lemma 3.1, Theorems 4.2 and 4.3, Section 5.2, Proposition 1.4), and assembles global Theorem 1.1 and Corollary 1.3 under explicit named hypothesis structures isolating cited published theorems and the smooth pseudo-Riemannian manifold calculus bridge. Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- [comparator/](comparator/) — 14-target companion `lake comparator` challenge ([comparator/Challenge.lean](comparator/Challenge.lean)) and configuration ([comparator/comparator.json](comparator/comparator.json)) comparing all 14 declarations against `lean/`. See [comparator/README.md](comparator/README.md).

## License

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
