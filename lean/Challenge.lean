module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.Isometry
-- Adapted by Michael King, 2026, from Joost de Winter's octagon files (moser-worm-cover, Apache 2.0). See NOTICE.

/-! # The hexagon theorem, rotations and shifts only. Statement only; the proof is in `Solution.lean`. -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

noncomputable section

namespace MoserWorm

/-- The Euclidean plane, with its usual norm and Lebesgue measure. -/
abbrev Plane := ℂ

/-- The closed unit interval `[0, 1] ⊂ ℝ` parametrizing planar unit arcs. -/
abbrev I01 : Set ℝ := Icc 0 1

/-- Euclidean arc length of `γ : ℝ → Plane` over `[0, 1]`, given by total variation `eVariationOn γ I01`. -/
def arcLength (γ : ℝ → Plane) : ℝ≥0∞ := eVariationOn γ I01

/-- Image (trace) `γ '' [0, 1]` of a parametrized planar curve `γ`. -/
def trace (γ : ℝ → Plane) : Set Plane := γ '' I01

/-- Predicate asserting that `γ` is continuous on `[0, 1]` with total Euclidean arc length `1`. -/
def IsUnitArc (γ : ℝ → Plane) : Prop :=
  ContinuousOn γ I01 ∧ arcLength γ = 1

/-- Orientation-preserving rigid motion of the plane: rotation + translation, no reflection. -/
def IsRigidMotion (g : Plane ≃ᵢ Plane) : Prop :=
  ∃ u t : ℂ, ‖u‖ = 1 ∧ ∀ z, g z = u * z + t

/-- Coverage by orientation-preserving rigid motions only (`C_13a` convention). -/
def CoversRigid (K : Set Plane) (γ : ℝ → Plane) : Prop :=
  ∃ g : Plane ≃ᵢ Plane, IsRigidMotion g ∧ g '' trace γ ⊆ K

/-- A subset `K ⊆ ℂ` is a rigid universal cover if it covers every unit-length planar arc by rigid motions. -/
def IsRigidUniversalCover (K : Set Plane) : Prop :=
  ∀ γ, IsUnitArc γ → CoversRigid K γ

/-- A convex rigid universal cover (Moser's convex worm cover problem, `C_13a`). -/
def IsConvexRigidUniversalCover (K : Set Plane) : Prop :=
  Convex ℝ K ∧ IsRigidUniversalCover K

end MoserWorm

end

theorem moser_hexagon : ∃ K : Set ℂ, K = {z : ℂ |
      -z.re - 987 / 6250 * z.im ≤ 1233397 / 5000000 ∧
      -z.re - 50637 / 100000 * z.im ≤ 1269823 / 5000000 ∧
      -z.im ≤ 1699567 / 10000000 ∧
      z.re + 11037 / 12500 * z.im ≤ 3054033 / 10000000 ∧
      45023 / 50000 * z.re + z.im ≤ 2740321 / 10000000 ∧
      30447 / 50000 * z.re + z.im ≤ 2884643 / 10000000} ∧
    MoserWorm.IsConvexRigidUniversalCover K ∧ MeasureTheory.volume K = _root_.ENNReal.ofReal
      (7757880295194700634386091449287593273633 / 31248305237100189377660000000000000000000) := by sorry

end
