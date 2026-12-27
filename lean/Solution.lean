module

public import MoserWormCover.WormDefs
public import MoserPolygon.Hexagon.Cover
-- Adapted by Michael King, 2026, from Joost de Winter's octagon files (moser-worm-cover, Apache 2.0). See NOTICE.

@[expose] public section

theorem moser_hexagon : ∃ K : Set ℂ, K = {z : ℂ |
      -z.re - 987 / 6250 * z.im ≤ 1233397 / 5000000 ∧
      -z.re - 50637 / 100000 * z.im ≤ 1269823 / 5000000 ∧
      -z.im ≤ 1699567 / 10000000 ∧
      z.re + 11037 / 12500 * z.im ≤ 3054033 / 10000000 ∧
      45023 / 50000 * z.re + z.im ≤ 2740321 / 10000000 ∧
      30447 / 50000 * z.re + z.im ≤ 2884643 / 10000000} ∧
    MoserWorm.IsConvexRigidUniversalCover K ∧ MeasureTheory.volume K = _root_.ENNReal.ofReal
      (7757880295194700634386091449287593273633 / 31248305237100189377660000000000000000000) :=
  MoserWorm.Polygon.hexagon_main

end
