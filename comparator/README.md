# Statement comparison with `lake comparator`

This directory holds the standalone statement challenge (`Challenge.lean`), the comparison configuration (`comparator.json`), and the Lake configuration (`lakefile.toml`) for comparing all 14 mapped theorem statements of `ProjectiveLO.Paper.Statements` against the proof library `ProjectiveLO` using `lake comparator`.

`Challenge.lean` imports only `ProjectiveLO.Paper.Statements` (which depends only on the definition modules under `ProjectiveLO/Defs/`) and leaves all 14 theorem proofs open (`sorry`). No proof module from `ProjectiveLO/Proofs/` is imported. The configuration `comparator.json` permits only Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`).

In addition, `lean/RegistryChallenge.lean`, `lean/RegistrySolution.lean`, and `lean/comparator.json` provide a completely self-contained, Mathlib-only Palomar Registry challenge and solution comparing strictly the arbitrary-dimension, 100%-unconditional Section 5.1 divided-difference rigidity and explicit `r_max = 2` curvature-formula blowup theorem (`section_5_1_divided_difference_and_rmax2_blowup`), with zero external-literature or smooth-manifold bridge parameters.

## Standard and paranoid runs

From the repository root on Linux with `lake`, `comparator`, and `bwrap` installed:

```sh
project=$(mktemp -d)
cp -R lean/ProjectiveLO lean/ProjectiveLO.lean lean/lean-toolchain lean/lake-manifest.json "$project/"
cp comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$project/"
(
  set -e
  cd "$project"
  lake comparator --config=comparator.json
  lake comparator --config=comparator.json --paranoid
)
```

## Selecting `nanoda 0.4.32`

To run the comparison with an external `nanoda 0.4.32` binary in place of the bundled kernel, add an `external_kernels` entry to a copy of `comparator.json` with `enable_nanoda` omitted or set to `false`:

```json
{
  "external_kernels": {
    "nanoda": ["/path/to/nanoda_bin"]
  }
}
```

Then run `lake comparator --config=<config>.json` and `lake comparator --config=<config>.json --paranoid` against that configuration file.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
