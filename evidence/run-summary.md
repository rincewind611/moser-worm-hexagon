# The two Lean runs

## Lean 4.36.0: this branch

December 27, 2026, 18:17 to 18:22 EST. [GitHub run 52186966032](https://github.com/rincewind611/moser-worm-hexagon/actions/runs/52186966032), at commit `f798d86a5c2cc752952a2930e09062ed568d570a`. A clean GitHub machine (Ubuntu 24.04) with a fresh installation of Lean 4.36.0 and Mathlib 4.36.0. The steps are in `.github/workflows/lean.yml`.

| Step | Result |
| --- | --- |
| File hashes, `verify.py`, `audit.py`, `check_data.py` | passed |
| `lake exe cache get`, then `lake build --no-build` for the 22 Mathlib modules this proof imports | passed, nothing had to be rebuilt |
| `lake build Solution` | passed, 130 s |
| `lake env lean Audit.lean` | passed: axioms `propext`, `Classical.choice` and `Quot.sound` only |
| `lake build Challenge` | passed, with its one expected `sorry` |

- Lake built the same 42 files as in the 4.33.1 run. With `Audit.lean` and `Challenge.lean`, all 44 Lean files were compiled.
- The printed theorem and axioms are the same as in `audit.log`, apart from possible differences in spacing.
- There were two warnings, the same two as in the 4.33.1 run. The one in `Sound.lean` is at line 299 here.
- The highest sampled memory in use on the whole machine during `lake build Solution` was 3,857 MiB (about 3.77 GiB), sampled every 5 seconds.
- The file counts, warnings, printed theorem and memory above were read from the logs. The logs are on the page of the run, for readers who are signed in to GitHub. GitHub removes them after a time, and they are not copied here.
- Not tested: a second kernel.

## Lean 4.33.1: the earlier version

**This run used the [4.33.1 version](https://github.com/rincewind611/moser-worm-hexagon/tree/c2a50485449395bbfd1b30fc11fb8e97c2d5cd4d), not the files on this branch.** The log files in this folder and `run-sources.sha256` belong to this run.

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
- Not tested in this run: `lake exe cache get`, a fresh installation, a second kernel and another computer.
