# HardnessReductionsLean

A Lean 4 project based on mathlib formalizing NP-hardness reductions.

## Setup

This project uses [elan](https://github.com/leanprover/elan) to manage the Lean toolchain
and [lake](https://github.com/leanprover/lake) as the build tool. The toolchain version is
pinned in `lean-toolchain` to match the mathlib version used by this project.

```sh
# Install elan if you don't already have it:
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh

# Fetch mathlib's prebuilt cache (much faster than building from source):
lake exe cache get

# Build the project:
lake build
```

## Structure

- `HardnessReductionsLean/` — library source, one file per reduction.
- `HardnessReductionsLean.lean` — root import file.
