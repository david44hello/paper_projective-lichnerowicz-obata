# The projective Lichnerowicz--Obata conjecture holds in every signature

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_projective-lichnerowicz-obata). The Section 5.1 theorem is registered on Palomar as [`PALOMAR-2026-12-06-000073` v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000073&version=1).

These Lean 4 proofs establish, with zero custom Lean axioms and no proof holes in `lean/ProjectiveLO/` or `lean/RegistrySolution.lean`, 14 mapped declarations organized into three parts:

- **Section 5.1 divided-difference rigidity & explicit `r_max = 2` curvature-formula blowup (compared in `RegistryChallenge.lean` vs `RegistrySolution.lean`):** proved unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero external hypotheses and zero `decide` — Levi-Civita ODE integration `F(t) = a (1 - t)^{-C} t^{1 + r + C}`, constant equality `a_i = a_j` from bounded weighted divided differences on `U_r`, strict exponent bounds `-2 < C < 1 - r` forcing `r = 2` and `-2 < C < -1` for `r >= 2` and `a != 0` as consequences of both ordered scaling-ray endpoint-vanishing assumptions into `0` and `1`, the algebraic identity equating the explicit real-valued curvature formulas `diagMetricNegGaussCurv` and `rmax2CurvEig` (for `ρ₁ ≠ ρ₂` and `F(ρ₁), F(ρ₂) ≠ 0`, whose geometric interpretation as Gaussian curvature uses the standard coordinate formula for a smooth nondegenerate diagonal metric), two-step Rolle trapezoid remainder `F'''(ξ)/24` (for `C³` profiles on `[ρ₁, ρ₂]`), and unboundedness of the explicit curvature formula on `U_2` (for `a != 0` and `-2 < C < -1`).
- **11 companion unconditional library declarations (`ProjectiveLO.Paper.Theorems`, outside `RegistryChallenge.lean`):** the six geometric sharpness and all-orders VSI declarations (Theorem 1.2 Heisenberg nilmanifold products $M^3 \times T^{n-3}$, Proposition 1.5 and Section 7 noncompact projective flow, and Proposition 6.1(1)--(3) all-orders VSI obstruction for $k \ge 4$), plus Lemma 2.1, Lemma 3.1, Theorems 4.2 & 4.3, Section 5.2, and Proposition 1.4 algebraic/analytic cores.
- **2 explicitly parameterized Part III global declarations (`ProjectiveLO.Paper.theorem_1_1_main` and `corollary_1_3_groups`, outside `RegistryChallenge.lean`):** assemble global Theorem 1.1 and Corollary 1.3(1)--(3), isolating the cited theorems and the case `D(g) = 1` (`ExternalLiterature`) and the geometric steps that the paper proves in Sections 1–5 (`SmoothD2Bridge` and `Corollary13Context`, the latter also with Kobayashi's theorem) as explicit named parameters. `Proofs/PackageExample.lean` proves that the inputs `ExternalLiterature`, `SmoothD2Bridge` and `Corollary13Context` hold together for the closed Heisenberg manifold of Theorem 1.2 in signature (2, 1). The bridge input holds there because every projective field on this manifold is affine.

The [guide](WHAT_TO_READ.md) identifies the precise statements, proof structure, Mathlib/decide disclosures, and verification checks.

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
