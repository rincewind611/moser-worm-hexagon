# Third-party notices

The three files in `MoserWormCover/` come from the repository [c13a-moser-convex-worm-cover](https://github.com/math-optimization-problems/c13a-moser-convex-worm-cover) by G. Du, commit `046dd6f`, folder `upper-bound-lean`. The definitions in `Challenge.lean` are the same. `WormDefs.lean` and `PlanarGeometry.lean` are unchanged copies. In `FiniteArcReduction.lean`, Michael King's project changed two lemma names in 20 places for Lean 4.33.1 (`ite_eq_left` to `if_pos`, `ite_eq_right` to `if_neg`) and added one comment line that says so; see `framework-4.33.1.patch`. Copyright 2026 G. Du, Apache License 2.0.

Those files adapt the Lean project [moser-worm-improved-bounds](https://github.com/ethan-keller/moser-worm-improved-bounds) that belongs to the paper *Improved bounds for universal convex covers of unit arcs* ([arXiv:2609.21968](https://arxiv.org/abs/2609.21968)). Copyright 2026 Ethan Keller, Apache License 2.0.

This notice was written by Joost de Winter for [moser-worm-cover](https://github.com/JoostdeWinter/moser-worm-cover) and edited here to describe that change. The files in `MoserPolygon/` outside `Hexagon/`, and `tools/convert.py`, are Joost de Winter's, Apache License 2.0; the changed ones are listed in `../NOTICE`.
