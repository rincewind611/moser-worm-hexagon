# The Lean 4.33.1 run

**This run used the [4.33.1 version](https://github.com/rincewind611/moser-worm-hexagon/tree/c2a50485449395bbfd1b30fc11fb8e97c2d5cd4d), not the files on this branch.**

December 27, 2026, 16:42 to 16:54 EST. One Mac (M1, 8 GB). Lean 4.33.1, with Mathlib 4.33.1 already installed. The network was blocked.

| Command, from `lean/` | Exit code | Time | Output |
| --- | --- | --- | --- |
| `lake build Solution` | 0 | 642 s | `build.log` |
| `lake env lean Audit.lean` | 0 | 14 s | `audit.log` |
| `lake env lean Challenge.lean` | 0 | 9 s | `challenge.log` |

- Before the build, `lake build --no-build` confirmed that the 22 Mathlib modules this proof imports were already built. No library file was rebuilt.
- Lake built 42 files. With `Audit.lean` and `Challenge.lean`, all 44 Lean files were compiled.
- We let only one Lean process work at a time. All processes together used at most 1.72 GiB of memory.
- There were two warnings. `Sound.lean:300` has a large exponent that Lean left unevaluated at that point. `Challenge.lean:57` has the `sorry` in the file that only states the theorem. The proof does not import that file.
- `run-sources.sha256` lists the files in `lean/` that were used. They are the same as the files in the 4.33.1 version.
- Not tested: `lake exe cache get`, a fresh installation, Lean 4.36.0, a second kernel and another computer.
