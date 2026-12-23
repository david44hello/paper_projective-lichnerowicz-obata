# The projective Lichnerowicz–Obata conjecture holds in every signature

**Author:** Dave Goel  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/LIQUP.SHEJK  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25550899  

## Abstract

The classical projective Lichnerowicz–Obata conjecture asks whether a closed pseudo-Riemannian manifold can admit a continuous family of non-affine projective symmetries without having constant sectional curvature (positive in the Riemannian case). Following Matveev's resolution of the Riemannian case and the Lorentzian theorem of Bolsinov, Matveev, and Rosemann, higher indefinite signatures (p, q) (p, q ≥ 2) remained open. We prove the closed-manifold projective Lichnerowicz–Obata conjecture in every indefinite signature. Specifically, on any closed connected smooth indefinite manifold (M^n, g) (p, q ≥ 1), every projective vector field is affine, with no constant-curvature exception and no completeness, orientability, analyticity, or curvature hypotheses. This contrasts sharply with the conformal Lichnerowicz conjecture, which Frances disproved for all p, q ≥ 2. We also establish complete sharpness: while affine fields on closed Lorentzian surfaces are Killing, extending the 3-dimensional Lorentzian Heisenberg construction of Boubel and Mounoud produces closed non-flat manifolds with non-Killing affine flows in every indefinite signature of dimension n ≥ 3, and compactness is necessary even for complete projective flows. Geometrically, we prove that every single-block metric for a non-constant real Jordan block of size k ≥ 4 of the Sinjukov endomorphism has vanishing scalar curvature invariants to all orders, explaining why curvature-based methods stalled, and we bypass them via a maximum principle on compact spectral level sets that also yields a standalone rigidity obstruction without symmetry assumptions.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_projective-lichnerowicz-obata/tree/v3/lean (checked with `lake comparator` using `nanoda` 0.4.32; Palomar entry `PALOMAR-2026-12-06-000073` v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000073&version=1 registers 1 selected statement, for a step of Section 5.1, on tag https://github.com/david44hello/paper_projective-lichnerowicz-obata/tree/v2.05/lean ). 6 of 14 checked statements are proved unconditionally (in frame components Proposition 6.1 in four statements and Theorem 1.2, its vector field and curvature only on the three-dimensional factor, and Proposition 1.5 for a flat base metric with curvature formulas as definitions), and 8 (proof steps for Proposition 1.4, Lemmas 2.1 and 3.1, Theorems 4.2 and 4.3, and Sections 5.1 and 5.2, and abstract last steps of Theorem 1.1 and Corollary 1.3) are proved from geometric steps that this paper proves by hand in Sections 1–5, partly using cited results, and, for the two last steps, from cited theorems, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 1.1, 1.2, 4.2, and 4.3, Corollary 1.3, Propositions 1.4, 1.5, and 6.1, and Lemmas 2.1, 3.1, and 4.1 are not formalized as stated.

Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).

## Contents

- `Goel_projective_lichnerowicz_obata_every_signature_v3.pdf` — the paper (v3, 23 pages; Hexagon https://hexagonmath.org/2612.00545, Zenodo all versions https://doi.org/10.5281/zenodo.24884424).
- `Goel_projective_lichnerowicz_obata_every_signature_v3.tex` — self-contained LaTeX source (v3; all TikZ/pgfplots figures inlined).
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — full 14-target `lake comparator` challenge and configuration.
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`Goel_projective_lichnerowicz_obata_every_signature_v3.pdf`, `Goel_projective_lichnerowicz_obata_every_signature_v3.tex`):** All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:14:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981274** (`2026-12-23 04:28:17 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
