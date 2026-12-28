# A convex hexagon of area 0.248266 for Moser's worm problem without reflections, checked in Lean 4

Moser's worm problem asks for the smallest area of a set in the plane that can cover every curve of length 1. Here the set is convex, and a curve may be rotated and shifted but **not reflected**.

This repository proves that a hexagon of area

    7757880295194700634386091449287593273633 / 31248305237100189377660000000000000000000 = 0.24826563349...

covers every such curve.

**This branch is the Lean 4.36.0 version.** Lean's kernel checked the whole argument on a [clean GitHub machine](https://github.com/rincewind611/moser-worm-hexagon/actions/runs/52186966032), using only the axioms `propext`, `Classical.choice` and `Quot.sound`. The [Lean 4.33.1 version](https://github.com/rincewind611/moser-worm-hexagon/tree/c2a50485449395bbfd1b30fc11fb8e97c2d5cd4d) passed the same check on our own Mac. The two versions differ in two lemma names in four framework files, in the version files and in comments. Neither uses `native_decide`, and neither has a `sorry` in the proof.

**This is an application of Joost de Winter's work.** The method, the checker, the search program and almost all of the Lean framework are from [moser-worm-cover](https://github.com/JoostdeWinter/moser-worm-cover), where de Winter proves the same kind of result for an octagon of area 0.2485967593.... The new parts are the shape, its certificate and the Lean files that connect them to de Winter's framework.

**It is not the smallest area claimed.** On December 27, 2026, Roberto Blanco Gómez announced a decagon of area 0.2479485223 ([Zenodo 25688823](https://doi.org/10.5281/zenodo.25688823), [pull request 1590](https://github.com/teorth/optimizationproblems/pull/1590)). Blanco Gómez reports exact computer checks; we are unaware of a Lean proof for that claim as of December 27. We have not independently checked it. If that claim holds, the area proved here is not the record.

As of our search on December 27, 2026, this is the smallest area with a full Lean proof that we know of for rotations and shifts only. De Winter's octagon is next. Smaller areas are known when reflections are allowed; that is a different version of the problem.

## What is proved

The theorem is `moser_hexagon` in `lean/Solution.lean`. In words: the set of points (x, y) that satisfy

    -x - (987/6250) y       ≤ 1233397/5000000
    -x - (50637/100000) y   ≤ 1269823/5000000
    -y                      ≤ 1699567/10000000
     x + (11037/12500) y    ≤ 3054033/10000000
     (45023/50000) x + y    ≤ 2740321/10000000
     (30447/50000) x + y    ≤ 2884643/10000000

is convex, contains every continuous curve of length exactly 1 after some rotation and shift, and has exactly the area above. `lean/Challenge.lean` states the theorem again with every definition it needs, using only Mathlib. That file contains the one `sorry` in this repository, because it states the goal without proving it. The proof does not import it.

This is an upper bound. The theorem does not say that this is the smallest possible shape.

## Check it

**Certificate, no Lean.** You need Python 3.9 or later and no other packages. Run these from this folder:

    python3 verify.py certificate/hexagon_cover.json.xz
    python3 audit.py certificate/hexagon_cover.json.xz
    python3 check_data.py

`verify.py` and `audit.py` are de Winter's two exact checkers, unchanged. Each prints `PASS` and the area. They check the 54,173 final cases and rely on the written argument in de Winter's paper. `check_data.py` confirms that the data Lean reads is exactly what de Winter's converter makes from the certificate. On our Mac, `verify.py` took 6 seconds, `audit.py` 12 seconds and `check_data.py` about a minute.

**Full proof.** From the `lean/` folder, with Lean 4.36.0 and Mathlib 4.36.0:

    lake exe cache get
    lake build Solution
    lake env lean Audit.lean

The last command should print the theorem and its three axioms, as in `evidence/audit.log`.

On December 27, 2026, all three commands passed on a clean GitHub machine with a fresh installation. The build took 130 seconds, after about 80 seconds to install Lean and fetch the ready-made Mathlib files. The highest memory in use on the whole machine during the build was about 3.77 GiB, sampled every 5 seconds. On one Mac (M1, 8 GB), the 4.33.1 version took about 11 minutes with only one Lean process working at a time, and used at most 1.72 GiB.

## Status

- Lean 4.36.0 compiled all 44 Lean files of this version on December 27, 2026 ([the run](https://github.com/rincewind611/moser-worm-hexagon/actions/runs/52186966032), at commit `f798d86`). Only the descriptions and file hashes have changed since that commit. See `evidence/run-summary.md`.
- Lean 4.33.1 compiled all 44 Lean files of the 4.33.1 version on the same day.
- Each run had two warnings. One is about a large exponent, at line 299 of `Sound.lean` (line 300 in the 4.33.1 version). The other is for the `sorry` in `Challenge.lean`, at line 57, which is explained above.
- De Winter's sources are for Lean 4.36.0, and here all eleven framework files are unchanged copies. `lean/framework-4.33.1.patch` holds the changes that the 4.33.1 version makes to them.
- Two of the 54,173 final cases first used 79 pairs of points, and de Winter's Lean data format holds at most 78. We solved those two cases again, with 76 pairs each. All the certificate checks were then run on the repaired file.
- No second kernel has checked this proof, and no person outside the project has reviewed it. AI systems reviewed the work, but that is not independent verification.

| Path | Content |
| --- | --- |
| `lean/` | the Lean proof |
| `certificate/` | the shape and the certificate (1.1 MB) |
| `verify.py`, `audit.py` | de Winter's two exact checkers |
| `check_data.py` | compares the certificate with the Lean data |
| `evidence/` | a summary of both runs, and the logs and file hashes of the 4.33.1 run |
| `lean/formalization.yaml` | sources, authorship, AI use and limits, in a standard format |
| `.github/workflows/lean.yml` | the check on a clean GitHub machine |
| `NOTICE`, `licenses/` | sources, changed files and licenses |

## Credits and AI use

- **Joost de Winter:** the method for any convex polygon, the certificate format, the search program, the checkers, the converter and the Lean framework.
- **Ethan Keller** ([arXiv:2609.21968](https://arxiv.org/abs/2609.21968)) and **G. Du** ([Lean files](https://github.com/math-optimization-problems/c13a-moser-convex-worm-cover)): the reduction from curves to finite cases. Du adapted Keller's Lean files to rotations and shifts.
- **Alex Gu** ([files](https://github.com/FireflySentinel/optimization-constants-llm-experiment/tree/a7dcaf1d16d13f4e0deb49af73783658c23d49c4/moser-worm-cover)): reading the path backwards where Keller reflects it.
- **Pranav Bijwe** ([repository](https://github.com/pranavbijwe/moser-worm-se2-record)): the starting shape, a hexagon of area 0.248489. Bijwe kept the side directions of **Tomás Correia's** hexagon of area 0.24849 ([Zenodo 25421571](https://doi.org/10.5281/zenodo.25421571)) and tightened its offsets.

The search for this shape, the repair of the two cases and the Lean run were done with Claude (Anthropic). The Lean files for this hexagon and the version change were done with Codex (OpenAI). Both were used to review the work. Michael King directed the work and is responsible for it.

License: Apache 2.0. See `NOTICE`.
