# The projective Lichnerowicz--Obata conjecture holds in every signature

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_projective-lichnerowicz-obata).

These Lean 4 proofs establish, with zero custom Lean axioms and zero proof holes in `lean/ProjectiveLO/` and `lean/RegistrySolution.lean`, 14 mapped declarations organized into three parts:

- **4 unconditional Sections 3--5 core analytic & geometric obstructions (compared in `RegistryChallenge.lean` vs `RegistrySolution.lean`):** proved unconditionally from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero external hypotheses — Lemma 3.1 (spectral Riccati ODE lock to `t(1 - t)` on `[0, 1]`, complex `z^2 + 1` escape to `Im > 1`, matrix trace-projector identity `tr(DP * A) = 0`, and Bézout vanishing of real generalized eigenvectors), Theorems 4.2 & 4.3 (exact Bolsinov--Matveev single-block polynomial invariant evaluation for arbitrary `k >= 2` and arbitrary `χ_rem ∈ ℝ[X]`, conjugate-pair positivity, and compact-space maximum-principle elimination of every `k_1 >= 2` Jordan block), Section 5.1 (Levi-Civita ODE integration, constant equality `a_i = a_j`, divided-difference exponent bounds `-2 < C < 1 - r` forcing `r = 2`, exact `r = 2` diagonal Gaussian curvature, trapezoid-rule remainder `F'''(ξ)/24`, and curvature blowup on `U_2`), and Section 5.2 (`r_max = 1` volume-density `C = -1` lock, canonical Jordan-block bivector commutator `[e_1 ∧ e_2, N] = -2 ε N^{k-1}` and centralizer quotient reduction, Möbius-flow curvature-operator divergence, clopen trace denominators, and Gallot--Tanno algebraic closure).
- **8 companion unconditional library declarations (`ProjectiveLO.Paper.Theorems`, outside `RegistryChallenge.lean`):** the six geometric sharpness and all-orders VSI declarations (Theorem 1.2 Heisenberg nilmanifold products $M^3 \times T^{n-3}$, Proposition 1.5 and Section 7 noncompact projective flow, and Proposition 6.1(1)--(3) all-orders VSI obstruction for $k \ge 4$), plus the Lemma 2.1 canonical quadratic reduction core and the Proposition 1.4 2D Lorentzian surface algebraic core.
- **2 explicitly parameterized Part III global declarations (`ProjectiveLO.Paper.theorem_1_1_main` and `corollary_1_3_groups`, outside `RegistryChallenge.lean`):** assemble global Theorem 1.1 and Corollary 1.3(1)--(3) by invoking the four registered Sections 3--5 engines (`lemma_3_1.1`, `theorem_4_2_and_4_3.2.2.2`, `section_5_1.2.2.1`/`.2.2.2.2.2`, and `section_5_2.2.1`), isolating cited published theorems (`ExternalLiterature`) and the smooth pseudo-Riemannian manifold calculus bridge (`SmoothD2Bridge`, `Corollary13Context`) as explicit named parameters.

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
