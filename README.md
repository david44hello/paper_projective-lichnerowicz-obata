# The projective Lichnerowicz–Obata conjecture holds in every signature

**Author:** Dave Goel  
**Version:** 2.00 (December 6, 2026; First version: December 5, 2026; 23 pages)  
**Lean 4 formalization & Palomar registration:** [`v2.00`](https://github.com/david44hello/paper_projective-lichnerowicz-obata/tree/v2.00/lean) (`PALOMAR-2026-12-06-000073` v1)

## Abstract

The classical projective Lichnerowicz–Obata conjecture asks whether a closed pseudo-Riemannian manifold can admit a continuous family of non-affine projective symmetries without having constant sectional curvature (positive in the Riemannian case). Following Matveev's resolution of the Riemannian case and the Lorentzian theorem of Bolsinov, Matveev, and Rosemann, higher indefinite signatures (p, q) (p, q ≥ 2) remained open. We prove the closed-manifold projective Lichnerowicz–Obata conjecture in every indefinite signature. Specifically, on any closed connected smooth indefinite manifold (M^n, g) (p, q ≥ 1), every projective vector field is affine, with no constant-curvature exception and no completeness, orientability, analyticity, or curvature hypotheses. This contrasts sharply with the conformal Lichnerowicz conjecture, which Frances disproved for all p, q ≥ 2. We also establish complete sharpness: while affine fields on closed Lorentzian surfaces are Killing, extending the 3-dimensional Lorentzian Heisenberg construction of Boubel and Mounoud produces closed non-flat manifolds with non-Killing affine flows in every indefinite signature of dimension n ≥ 3, and compactness is necessary even for complete projective flows. Geometrically, we prove that every single-block metric for a non-constant real Jordan block of size k ≥ 4 of the Sinjukov endomorphism has vanishing scalar curvature invariants to all orders, explaining why curvature-based methods stalled, and we bypass them via a maximum principle on compact spectral level sets that also yields a standalone rigidity obstruction without symmetry assumptions. The core divided-difference and curvature-blowup obstructions, sharpness constructions, and vanishing-scalar-invariant obstruction are verified in Lean.

## Lean 4 Formalization & Palomar Registration

- **Palomar Registry Entry (`PALOMAR-2026-12-06-000073` v1, automated review: no problems identified):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000073&version=1
  - Registers the unconditional Section 5.1 divided-difference rigidity and explicit $r_{\max} = 2$ curvature-formula blowup theorem (`section_5_1_divided_difference_and_rmax2_blowup`), proved in Lean 4.35.0 from Lean's three standard axioms alone (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms, zero `sorry`, and zero `decide`, checked with `lake comparator` using `nanoda 0.4.32` and `con-ron`.
- **[lean/](lean/)** — Lean 4.35.0 formalization (library `ProjectiveLO`, Mathlib `v4.35.0`): 14 mapped declarations (12 unconditional declarations from Lean's three standard axioms alone — including the registered Section 5.1 theorem, Theorem 1.2, Proposition 1.5, Proposition 6.1, and the analytic/algebraic cores of Proposition 1.4 and Sections 2–5 — plus global Theorem 1.1 and Corollary 1.3 assembled under explicit named hypothesis structures for cited theorems and smooth manifold calculus). Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- **[comparator/](comparator/)** — 14-target full-library `lake comparator` challenge and configuration. See [comparator/README.md](comparator/README.md).

## Contents

- `Goel_projective_lichnerowicz_obata_every_signature.pdf` — standalone focused paper (version 2.00, 23 pages; Hexagon https://hexagonmath.org/2612.00545, Zenodo v2.00 https://doi.org/10.5281/zenodo.24909320, all versions https://doi.org/10.5281/zenodo.24884424).
- `projective_lichnerowicz_obata.tex` — self-contained LaTeX source (version 2.00; all TikZ/pgfplots figures inlined).
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — full 14-target `lake comparator` challenge and configuration.
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`Goel_projective_lichnerowicz_obata_every_signature.pdf`, `projective_lichnerowicz_obata.tex`):** All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
