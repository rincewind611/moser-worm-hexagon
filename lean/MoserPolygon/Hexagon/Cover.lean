module

public import MoserPolygon.Hexagon.Part00
public import MoserPolygon.Hexagon.Part01
public import MoserPolygon.Hexagon.Part02
public import MoserPolygon.Hexagon.Part03
public import MoserPolygon.Hexagon.Part04
public import MoserPolygon.Hexagon.Part05
public import MoserPolygon.Hexagon.Part06
public import MoserPolygon.Hexagon.Part07
public import MoserPolygon.Hexagon.Part08
public import MoserPolygon.Hexagon.Part09
public import MoserPolygon.Hexagon.Part10
public import MoserPolygon.Hexagon.Part11
public import MoserPolygon.Hexagon.Part12
public import MoserPolygon.Hexagon.Part13
public import MoserPolygon.Hexagon.Part14
public import MoserPolygon.Hexagon.Part15
public import MoserPolygon.Hexagon.Part16
public import MoserPolygon.Hexagon.Part17
public import MoserPolygon.Hexagon.Part18
public import MoserPolygon.Hexagon.Part19
public import MoserPolygon.Hexagon.Part20
public import MoserPolygon.Hexagon.Part21
public import MoserPolygon.Hexagon.Part22
public import MoserPolygon.Hexagon.Part23
public import MoserPolygon.Hexagon.Part24
public import MoserPolygon.Hexagon.Part25
public import MoserPolygon.Hexagon.Part26
public import MoserPolygon.Hexagon.Part27
import MoserPolygon.Load
import Mathlib.Tactic
-- Adapted by Michael King, 2026, from Joost de Winter's octagon files (moser-worm-cover, Apache 2.0). See NOTICE.

/-! # The hexagon covers every curve of length one, by rotations and shifts only -/

@[expose] public section

open MeasureTheory MoserWorm

namespace MoserWorm.Polygon

assemble_cases Hexagon

/-- Every curve of length one fits in the shape after a rotation and a translation. -/
theorem hexagon_covers : IsConvexRigidUniversalCover hexagon.K :=
  Shape.covers hexagon_ok fun W => Hexagon.B_eq ▸ Hexagon.holds W

/-- The area of the shape. -/
theorem hexagon_area : volume hexagon.K = ENNReal.ofReal
    (7757880295194700634386091449287593273633 / 31248305237100189377660000000000000000000) := by
  have h := Shape.K_area hexagon_ok 7757880295194700634386091449287593273633 31248305237100189377660000000000000000000 (by norm_num) (by decide +kernel)
  exact_mod_cast h

theorem optimalRigidArea_le_hexagon : optimalRigidArea ≤ ENNReal.ofReal
    (7757880295194700634386091449287593273633 / 31248305237100189377660000000000000000000) :=
  hexagon_area ▸ optimalRigidArea_le hexagon_covers

/-- The shape in plain inequalities. -/
theorem hexagon_K_eq : hexagon.K = {z : ℂ |
    -z.re - 987 / 6250 * z.im ≤ 1233397 / 5000000 ∧
    -z.re - 50637 / 100000 * z.im ≤ 1269823 / 5000000 ∧
    -z.im ≤ 1699567 / 10000000 ∧
    z.re + 11037 / 12500 * z.im ≤ 3054033 / 10000000 ∧
    45023 / 50000 * z.re + z.im ≤ 2740321 / 10000000 ∧
    30447 / 50000 * z.re + z.im ≤ 2884643 / 10000000} := by
  have key (i : ℕ) (a b c d h : ℕ) (hn : hexagon.n i = ⟨a, b, c, d⟩) (hc : hexagon.c i = h) (z : ℂ) :
      ((hexagon.D : ℝ) * dot (hexagon.n i) z ≤ hexagon.c i ↔
        10000000 * (((a : ℝ) - b) * z.re + ((c : ℝ) - d) * z.im) ≤ h) := by
    rw [hn, hc]; exact Iff.rfl
  ext z
  constructor
  · intro H
    have h0 := (key 0 _ _ _ _ 15417462500 rfl rfl z).mp (H 0 (by decide))
    have h1 := (key 1 _ _ _ _ 253964600000 rfl rfl z).mp (H 1 (by decide))
    have h2 := (key 2 _ _ _ _ 1699567 rfl rfl z).mp (H 2 (by decide))
    have h3 := (key 3 _ _ _ _ 38175412500 rfl rfl z).mp (H 3 (by decide))
    have h4 := (key 4 _ _ _ _ 137016050000 rfl rfl z).mp (H 4 (by decide))
    have h5 := (key 5 _ _ _ _ 144232150000 rfl rfl z).mp (H 5 (by decide))
    push_cast at h0 h1 h2 h3 h4 h5
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩ i hi
    have hi' : i < 6 := hi
    interval_cases i
    · refine (key 0 _ _ _ _ 15417462500 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 1 _ _ _ _ 253964600000 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 2 _ _ _ _ 1699567 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 3 _ _ _ _ 38175412500 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 4 _ _ _ _ 137016050000 rfl rfl z).mpr ?_; push_cast; linarith
    · refine (key 5 _ _ _ _ 144232150000 rfl rfl z).mpr ?_; push_cast; linarith

theorem hexagon_main : ∃ K : Set ℂ, K = {z : ℂ |
      -z.re - 987 / 6250 * z.im ≤ 1233397 / 5000000 ∧
      -z.re - 50637 / 100000 * z.im ≤ 1269823 / 5000000 ∧
      -z.im ≤ 1699567 / 10000000 ∧
      z.re + 11037 / 12500 * z.im ≤ 3054033 / 10000000 ∧
      45023 / 50000 * z.re + z.im ≤ 2740321 / 10000000 ∧
      30447 / 50000 * z.re + z.im ≤ 2884643 / 10000000} ∧
    MoserWorm.IsConvexRigidUniversalCover K ∧ MeasureTheory.volume K = _root_.ENNReal.ofReal
      (7757880295194700634386091449287593273633 / 31248305237100189377660000000000000000000) :=
  ⟨hexagon.K, hexagon_K_eq, hexagon_covers, hexagon_area⟩

end MoserWorm.Polygon

end
