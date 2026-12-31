# Third-party components and attributions

The code authored for this work - `src/`, `dyn_instr` (the CIL source
instrumenter, submodule `deps/dyn_instr`), the benchmarks created for this
evaluation, the `scripts/` reproduction drivers, and the documentation - is our own and is
released under the MIT License (see `LICENSE`).

This repository and its Docker image additionally **redistribute** external open-source tools.
Each is unmodified and **remains under its own upstream license**; we claim no rights
over them.

## Third-party tools (each under its own upstream license)
- **DIG** (Dynamic Invariant Generator) - <https://github.com/dynaroars/dig>, commit `a6a4d04`
  - built from the pinned commit into the prebuilt image (`deps/dig/`).
- **Ultimate Automizer** 0.2.2 - <https://github.com/ultimate-pa/ultimate>
  the pinned release, downloaded and sha256-verified into the image (`deps/UAutomizer-linux-0.2.2/`).
- **T2** - <https://github.com/mmjb/T2>, commit `10f1373`
  - prebuilt binary from the `tacas2027` release (placed at `deps/T2/` in the image).
- **FuncTion** - <https://github.com/caterinaurban/function>, commit `bdeeae1`
  - prebuilt binary from the `tacas2027` release (placed at `deps/function/` in the image).
- **Apron** 4.07.0 - <https://github.com/antoinemine/apron>
  - shared libraries for FuncTion, from the `tacas2027` release (placed at `deps/function/aprondeps/` in the image).

The prebuilt image `drnla-repro-image.tar.gz` therefore contains all of these tools; see each
project's repository for its full license text.

## Benchmark provenance
Benchmarks are adapted, under their original terms, from the sources documented
in `benchmarks/README.md` and `benchmarks/real-world/README.md` - including the
SV-COMP `nla-digbench` suite and the CTL benchmark suite of Cook & Koskinen (2013).
