module

public import MoserPolygon.Sound
public import Mathlib.Analysis.Convex.Radon
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic

/-!
# The polygon

`Shape` holds a convex polygon with whole numbers only. The test `Shape.OK` is
evaluated by the kernel. It gives the exact area, a segment of length one inside the
polygon, and the statement about balanced sets of sides (`Shape.escapes`).
-/

@[expose] public section

open Finset MeasureTheory MoserWorm MoserWorm.UpperBound

namespace MoserWorm.Polygon

noncomputable section

/-! ## The area of a fan of triangles -/

section Fan

theorem comb3 {s : Set Plane} (hs : Convex ℝ s) {o a b : Plane} (ho : o ∈ s) (ha : a ∈ s)
    (hb : b ∈ s) {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (h1 : u + v + w = 1) :
    u • o + v • a + w • b ∈ s := by
  have := hs.sum_mem (t := univ) (w := ![u, v, w]) (z := ![o, a, b])
    (fun i _ => by fin_cases i <;> simpa) (by simpa [Fin.sum_univ_succ, add_assoc] using h1)
    (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_succ, add_assoc] using this

theorem mem_triangle {o a b x : Plane} (hD : 0 < cross (a - o) (b - o))
    (h0 : 0 ≤ cross (b - a) (x - a)) (h1 : 0 ≤ cross (a - o) (x - o))
    (h2 : cross (b - o) (x - o) ≤ 0) : x ∈ convexHull ℝ ({o, a, b} : Set Plane) := by
  set Δ := cross (a - o) (b - o) with hΔ
  have hm : (cross (b - a) (x - a) / Δ) • o + (-cross (b - o) (x - o) / Δ) • a +
      (cross (a - o) (x - o) / Δ) • b = x := by
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    all_goals
      field_simp
      simp only [hΔ, cross_apply, Complex.sub_re, Complex.sub_im]
      ring
  have hs : cross (b - a) (x - a) / Δ + -cross (b - o) (x - o) / Δ + cross (a - o) (x - o) / Δ
      = 1 := by
    field_simp
    simp only [hΔ, cross_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [← hm]
  have hsub := subset_convexHull ℝ ({o, a, b} : Set Plane)
  exact comb3 (convex_convexHull ℝ _) (hsub (by simp)) (hsub (by simp)) (hsub (by simp))
    (div_nonneg h0 hD.le) (div_nonneg (by linarith) hD.le) (div_nonneg h1 hD.le) hs

/-- The corners `p 0, …, p (m + 1)` in counterclockwise order. -/
structure IsFan (K : Set Plane) (p : ℕ → Plane) (m : ℕ) : Prop where
  pos : 1 ≤ m
  convex : Convex ℝ K
  mem : ∀ i ≤ m + 1, p i ∈ K
  side : ∀ x ∈ K, ∀ i ≤ m, 0 ≤ cross (p (i + 1) - p i) (x - p i)
  last : ∀ x ∈ K, cross (p (m + 1) - p 0) (x - p 0) ≤ 0
  turn : ∀ a b, 1 ≤ a → a < b → b ≤ m + 1 → 0 < cross (p a - p 0) (p b - p 0)

def fanTri (p : ℕ → Plane) (j : ℕ) : Set Plane := convexHull ℝ {p 0, p j, p (j + 1)}

variable {K : Set Plane} {p : ℕ → Plane} {m : ℕ}

theorem IsFan.eq_union (h : IsFan K p m) : K = ⋃ j ∈ Icc 1 m, fanTri p j := by
  apply Set.Subset.antisymm
  · intro x hx
    have h1 : 0 ≤ cross (p 1 - p 0) (x - p 0) := h.side x hx 0 (Nat.zero_le _)
    have hex : ∃ j, 1 ≤ j ∧ j ≤ m ∧ 0 ≤ cross (p j - p 0) (x - p 0) ∧
        cross (p (j + 1) - p 0) (x - p 0) ≤ 0 := by
      by_contra hno
      push Not at hno
      have hall : ∀ j, j ≤ m → 0 ≤ cross (p (j + 1) - p 0) (x - p 0) ∧
          (1 ≤ j → 0 < cross (p (j + 1) - p 0) (x - p 0)) := by
        intro j
        induction j with
        | zero => exact fun _ => ⟨h1, fun h => absurd h (by omega)⟩
        | succ j ih =>
          intro hj
          have := hno (j + 1) (by omega) hj (ih (by omega)).1
          exact ⟨this.le, fun _ => this⟩
      exact absurd ((hall m le_rfl).2 h.pos) (not_lt.mpr (h.last x hx))
    obtain ⟨j, hj1, hjm, ha, hb⟩ := hex
    refine Set.mem_iUnion₂.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjm⟩, ?_⟩
    exact mem_triangle (h.turn j (j + 1) hj1 (by omega) (by omega)) (h.side x hx j hjm) ha hb
  · refine Set.iUnion₂_subset fun j hj => ?_
    obtain ⟨hj1, hjm⟩ := mem_Icc.mp hj
    refine convexHull_min ?_ h.convex
    rintro _ (rfl | rfl | rfl)
    · exact h.mem _ (by omega)
    · exact h.mem _ (by omega)
    · exact h.mem _ (by omega)

theorem fanTri_compact (p : ℕ → Plane) (j : ℕ) : IsCompact (fanTri p j) :=
  (((Set.finite_singleton _).insert _).insert _).isCompact_convexHull (𝕜 := ℝ)

theorem IsFan.compact (h : IsFan K p m) : IsCompact K := by
  rw [h.eq_union]
  exact (Icc 1 m).isCompact_biUnion fun j _ => fanTri_compact p j

theorem cross_convex_le (u o : Plane) : Convex ℝ {x : Plane | cross u (x - o) ≤ 0} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at *
  have : cross u (a • x + b • y - o) = a * cross u (x - o) + b * cross u (y - o) := by
    obtain rfl : a = 1 - b := by linarith
    simp only [cross_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [this]
  nlinarith [mul_nonneg ha (neg_nonneg.mpr hx), mul_nonneg hb (neg_nonneg.mpr hy)]

theorem cross_neg_left (u v : Plane) : cross (-u) v = -cross u v := by
  simp only [cross_apply, Complex.neg_re, Complex.neg_im]; ring

theorem IsFan.disjoint (h : IsFan K p m) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ m) :
    AEDisjoint volume (fanTri p i) (fanTri p j) := by
  have hself (u : Plane) : cross u 0 = 0 := by simp [cross_apply]
  have h1 : fanTri p i ⊆ {x | cross (p j - p 0) (x - p 0) ≤ 0} := by
    apply convexHull_min _ (cross_convex_le _ _)
    rintro _ (rfl | rfl | rfl)
    · simp
    · have := h.turn i j hi hij (by omega)
      rw [cross_swap] at this
      simp only [Set.mem_ofPred_eq]; linarith
    · rcases eq_or_lt_of_le (show i + 1 ≤ j by omega) with he | hlt
      · subst he
        simp only [Set.mem_ofPred_eq, cross_self]; exact le_rfl
      · have := h.turn (i + 1) j (by omega) hlt (by omega)
        rw [cross_swap] at this
        simp only [Set.mem_ofPred_eq]; linarith
  have h2 : fanTri p j ⊆ {x | cross (-(p j - p 0)) (x - p 0) ≤ 0} := by
    apply convexHull_min _ (cross_convex_le _ _)
    rintro _ (rfl | rfl | rfl)
    · simp
    · simp only [Set.mem_ofPred_eq, cross_neg_left, cross_self]; simp
    · have := h.turn j (j + 1) (by omega) (by omega) (by omega)
      simp only [Set.mem_ofPred_eq, cross_neg_left]; linarith
  have hne : p j - p 0 ≠ 0 := by
    intro h0
    have := h.turn i j hi hij (by omega)
    rw [h0, hself] at this
    exact lt_irrefl _ this
  refine measure_mono_null ?_ (volume_cross_line (p j - p 0) (p 0) hne)
  rintro x ⟨hx, hy⟩
  have a1 := h1 hx
  have a2 := h2 hy
  simp only [Set.mem_ofPred_eq, cross_neg_left] at a1 a2 ⊢
  linarith

theorem IsFan.volume (h : IsFan K p m) :
    volume K = ENNReal.ofReal (∑ j ∈ Icc 1 m, cross (p j - p 0) (p (j + 1) - p 0) / 2) := by
  have hpos : ∀ j ∈ Icc 1 m, 0 < cross (p j - p 0) (p (j + 1) - p 0) := fun j hj => by
    obtain ⟨h1, h2⟩ := mem_Icc.mp hj
    exact h.turn j (j + 1) h1 (by omega) (by omega)
  conv_lhs => rw [h.eq_union]
  rw [measure_biUnion_finset₀, ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun j hj => ?_
    rw [fanTri, volume_triangle, abs_of_pos (hpos j hj)]
  · exact fun j hj => (div_pos (hpos j hj) two_pos).le
  · intro i hi j hj hij
    obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
    obtain ⟨hj1, hj2⟩ := mem_Icc.mp hj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact h.disjoint hi1 hlt hj2
    · exact (h.disjoint hj1 hlt hi2).symm
  · exact fun j _ => (fanTri_compact p j).isClosed.measurableSet.nullMeasurableSet

end Fan

/-! ## Halfplanes with a common point -/

theorem halfplanes_meet {m : ℕ} (N : ℕ → V) (c : ℕ → ℝ)
    (h : ∀ i j l, i < m → j < m → l < m → i ≤ j → j ≤ l →
      ∃ t : Plane, dot (N i) t ≤ c i ∧ dot (N j) t ≤ c j ∧ dot (N l) t ≤ c l) :
    ∃ t : Plane, ∀ i < m, dot (N i) t ≤ c i := by
  have hc (i : ℕ) : Convex ℝ {t : Plane | dot (N i) t ≤ c i} := by
    simp only [← inner_pl]
    exact convex_halfSpace_le
      ⟨fun a b => inner_add_right _ _ _, fun r a => inner_smul_right _ _ _⟩ _
  have := Convex.helly_theorem' (𝕜 := ℝ) (s := range m)
    (F := fun i => {t : Plane | dot (N i) t ≤ c i}) (fun i _ => hc i) ?_
  · obtain ⟨t, ht⟩ := this
    refine ⟨t, fun i hi => ?_⟩
    simp only [Set.mem_iInter] at ht
    exact ht i (Finset.mem_range.mpr hi)
  · intro I hI hcard
    rw [Complex.finrank_real_complex] at hcard
    have hmem (i : ℕ) : i ∈ I ↔ i ∈ I.sort (· ≤ ·) := (Finset.mem_sort _).symm
    have hlen : (I.sort (· ≤ ·)).length ≤ 3 := by rw [Finset.length_sort]; exact hcard
    have hsort : (I.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hlt (i : ℕ) (hi : i ∈ I) : i < m := Finset.mem_range.mp (hI hi)
    match hL : I.sort (· ≤ ·) with
    | [] =>
      refine ⟨0, ?_⟩
      simp only [Set.mem_iInter]
      intro i hi; rw [hmem, hL] at hi; simp at hi
    | [i] =>
      have hi := hlt i ((hmem i).mpr (by simp [hL]))
      obtain ⟨t, h1, h2, h3⟩ := h i i i hi hi hi le_rfl le_rfl
      refine ⟨t, ?_⟩
      simp only [Set.mem_iInter]
      intro k hk; rw [hmem, hL] at hk
      obtain rfl : k = i := by simpa using hk
      exact h1
    | [i, j] =>
      rw [hL] at hsort
      have hi := hlt i ((hmem i).mpr (by simp [hL]))
      have hj := hlt j ((hmem j).mpr (by simp [hL]))
      obtain ⟨t, h1, h2, h3⟩ := h i j j hi hj hj (by simpa using hsort) le_rfl
      refine ⟨t, ?_⟩
      simp only [Set.mem_iInter]
      intro k hk; rw [hmem, hL] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact h1
      · exact h2
    | [i, j, l] =>
      rw [hL] at hsort
      have hi := hlt i ((hmem i).mpr (by simp [hL]))
      have hj := hlt j ((hmem j).mpr (by simp [hL]))
      have hl := hlt l ((hmem l).mpr (by simp [hL]))
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hsort
      obtain ⟨t, h1, h2, h3⟩ := h i j l hi hj hl hsort.1.1 hsort.2.1
      refine ⟨t, ?_⟩
      simp only [Set.mem_iInter]
      intro k hk; rw [hmem, hL] at hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact h3
    | _ :: _ :: _ :: _ :: _ => rw [hL] at hlen; simp at hlen; omega

/-- Three halfplanes that open in a common direction have a common point. -/
theorem meet_of_dir {u v w d : V} (hu : u.x * d.x + u.y * d.y < 0) (hv : v.x * d.x + v.y * d.y < 0)
    (hw : w.x * d.x + w.y * d.y < 0) (a b c : ℝ) :
    ∃ t : Plane, dot u t ≤ a ∧ dot v t ≤ b ∧ dot w t ≤ c := by
  have key (z : V) (hz : z.x * d.x + z.y * d.y < 0) (r l : ℝ)
      (hl : |r| / -(z.x * d.x + z.y * d.y) ≤ l) : dot z ⟨l * d.x, l * d.y⟩ ≤ r := by
    rw [div_le_iff₀ (by linarith)] at hl
    have := neg_abs_le r
    simp only [dot]; nlinarith
  have pos (z : V) (hz : z.x * d.x + z.y * d.y < 0) (r : ℝ) :
      0 ≤ |r| / -(z.x * d.x + z.y * d.y) := div_nonneg (abs_nonneg _) (by linarith)
  have h1 := pos u hu a
  have h2 := pos v hv b
  have h3 := pos w hw c
  refine ⟨_, key u hu a (|a| / -(u.x * d.x + u.y * d.y) + |b| / -(v.x * d.x + v.y * d.y) +
    |c| / -(w.x * d.x + w.y * d.y)) (by linarith), key v hv b _ (by linarith),
    key w hw c _ (by linarith)⟩

/-- Three halfplanes whose normals are balanced, under the one condition that is needed. -/
theorem meet_of_balance {u v w : V} {p q r : ℝ} (hr : 0 < r) (hcr : crR u v ≠ 0)
    (hx : p * u.x + q * v.x + r * w.x = 0) (hy : p * u.y + q * v.y + r * w.y = 0)
    {a b c : ℝ} (h : 0 ≤ p * a + q * b + r * c) :
    ∃ t : Plane, dot u t ≤ a ∧ dot v t ≤ b ∧ dot w t ≤ c := by
  let t : Plane := ⟨(a * v.y - b * u.y) / crR u v, (b * u.x - a * v.x) / crR u v⟩
  have h1 : dot u t = a := by
    simp only [dot, t]; field_simp; simp only [crR]; ring
  have h2 : dot v t = b := by
    simp only [dot, t]; field_simp; simp only [crR]; ring
  refine ⟨t, h1.le, h2.le, ?_⟩
  have h3 : p * dot u t + q * dot v t + r * dot w t = 0 := by
    simp only [dot]; linear_combination t.re * hx + t.im * hy
  rw [h1, h2] at h3
  have : r * dot w t ≤ r * c := by linarith
  exact le_of_mul_le_mul_left this hr

/-! ## Polygons in whole numbers -/

/-- Three sides with positive weights. -/
structure Tri where
  i : ℕ
  j : ℕ
  l : ℕ
  p : ℕ
  q : ℕ
  r : ℕ

/-- The polygon `D (n i · x) ≤ h i` with corners `P i / e`. Side `i` joins the corners `i` and
`i + 1`. `T` lists the balanced sets, and `dirs` some directions that show that all other
triples of sides are not balanced. -/
structure Shape where
  N : List V
  h : List ℕ
  D : ℕ
  P : List V
  e : ℕ
  T : List Tri
  dirs : List V
  /-- two corners at distance at least one -/
  far : ℕ × ℕ

namespace Shape

variable (S : Shape)

def m : ℕ := S.N.length
def n (i : ℕ) : V := nth S.N V.zero i
def c (i : ℕ) : ℕ := nth S.h 0 i
def pt (i : ℕ) : V := nth S.P V.zero i

def sub (u v : V) : V := ⟨u.a + v.b, u.b + v.a, u.c + v.d, u.d + v.c⟩
/-- a quarter turn clockwise -/
def cw (u : V) : V := ⟨u.c, u.d, u.b, u.a⟩
def mul (k : ℕ) (u : V) : V := ⟨k * u.a, k * u.b, k * u.c, k * u.d⟩

def br (t : Tri) : Br :=
  ⟨t.p * S.c t.i + t.q * S.c t.j + t.r * S.c t.l,
    mul t.p (S.n t.i), mul t.q (S.n t.j), mul t.r (S.n t.l)⟩

def B : List Br := S.T.map S.br

def triOK (t : Tri) : Prop :=
  t.i < S.m ∧ t.j < S.m ∧ t.l < S.m ∧ 0 < t.r ∧ crP (S.n t.i) (S.n t.j) ≠ crN (S.n t.i) (S.n t.j) ∧
  t.p * (S.n t.i).a + t.q * (S.n t.j).a + t.r * (S.n t.l).a =
    t.p * (S.n t.i).b + t.q * (S.n t.j).b + t.r * (S.n t.l).b ∧
  t.p * (S.n t.i).c + t.q * (S.n t.j).c + t.r * (S.n t.l).c =
    t.p * (S.n t.i).d + t.q * (S.n t.j).d + t.r * (S.n t.l).d

def opens (i : ℕ) (d : V) : Prop := dtP (S.n i) d < dtN (S.n i) d

/-- The test that the kernel evaluates. -/
def OK : Prop :=
  (0 < S.D ∧ 0 < S.e ∧ 3 ≤ S.m) ∧
  (∀ i < S.m, ∀ j < S.m,
    S.D * dtP (S.n i) (S.pt j) ≤ S.c i * S.e + S.D * dtN (S.n i) (S.pt j)) ∧
  (∀ i < S.m, S.D * dtP (S.n i) (S.pt i) = S.c i * S.e + S.D * dtN (S.n i) (S.pt i)) ∧
  (∀ i < S.m, crP (cw (sub (S.pt ((i + 1) % S.m)) (S.pt i))) (S.n i) =
      crN (cw (sub (S.pt ((i + 1) % S.m)) (S.pt i))) (S.n i) ∧
    dtN (cw (sub (S.pt ((i + 1) % S.m)) (S.pt i))) (S.n i) <
      dtP (cw (sub (S.pt ((i + 1) % S.m)) (S.pt i))) (S.n i)) ∧
  (∀ b < S.m, ∀ a < b, 1 ≤ a → crN (sub (S.pt a) (S.pt 0)) (sub (S.pt b) (S.pt 0)) <
    crP (sub (S.pt a) (S.pt 0)) (sub (S.pt b) (S.pt 0))) ∧
  (S.far.1 < S.m ∧ S.far.2 < S.m ∧
    S.e * S.e + dtN (sub (S.pt S.far.1) (S.pt S.far.2)) (sub (S.pt S.far.1) (S.pt S.far.2)) ≤
      dtP (sub (S.pt S.far.1) (S.pt S.far.2)) (sub (S.pt S.far.1) (S.pt S.far.2))) ∧
  (∀ t ∈ S.T, S.triOK t) ∧
  (∀ l < S.m, ∀ j < l + 1, ∀ i < j + 1,
    (∃ d ∈ S.dirs, S.opens i d ∧ S.opens j d ∧ S.opens l d) ∨
      ∃ t ∈ S.T, t.i = i ∧ t.j = j ∧ t.l = l)

instance (t : Tri) : Decidable (S.triOK t) := by unfold triOK; infer_instance
instance (i : ℕ) (d : V) : Decidable (S.opens i d) := by unfold opens; infer_instance
set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
instance : Decidable S.OK := by unfold OK; infer_instance

/-- The set of points. -/
def K : Set Plane := {x | ∀ i < S.m, S.D * dot (S.n i) x ≤ S.c i}

def corner (i : ℕ) : Plane := ⟨(S.pt i).x / S.e, (S.pt i).y / S.e⟩

theorem sub_x (u v : V) : (sub u v).x = u.x - v.x := by
  simp only [sub, V.x]; push_cast; ring
theorem sub_y (u v : V) : (sub u v).y = u.y - v.y := by
  simp only [sub, V.y]; push_cast; ring
theorem mul_x (k : ℕ) (u : V) : (mul k u).x = k * u.x := by
  simp only [mul, V.x]; push_cast; ring
theorem mul_y (k : ℕ) (u : V) : (mul k u).y = k * u.y := by
  simp only [mul, V.y]; push_cast; ring

variable {S}

theorem K_convex : Convex ℝ S.K := by
  intro x hx y hy a b ha hb hab i hi
  have h1 := hx i hi
  have h2 := hy i hi
  have : (S.D : ℝ) * dot (S.n i) (a • x + b • y) =
      a * (S.D * dot (S.n i) x) + b * (S.D * dot (S.n i) y) := by
    simp only [dot, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [this]
  calc _ ≤ a * (S.c i : ℝ) + b * S.c i := by gcongr
    _ = S.c i := by rw [← add_mul, hab, one_mul]

theorem side_value (he : 0 < S.e) (i j : ℕ) : (S.D : ℝ) * dot (S.n i) (S.corner j) * S.e =
    S.D * dtP (S.n i) (S.pt j) - S.D * dtN (S.n i) (S.pt j) := by
  have : (S.e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  rw [← mul_sub, dtP_sub]
  simp only [dot, corner]; field_simp

theorem cross_corner (he : 0 < S.e) (a b o : ℕ) :
    cross (S.corner a - S.corner o) (S.corner b - S.corner o) =
      crR (sub (S.pt a) (S.pt o)) (sub (S.pt b) (S.pt o)) / (S.e * S.e) := by
  have : (S.e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  simp only [cross_apply, corner, Complex.sub_re, Complex.sub_im, crR, sub_x, sub_y]
  field_simp

theorem side_cross (hS : S.OK) {x : Plane} (hx : x ∈ S.K) {i : ℕ} (hi : i < S.m) :
    0 ≤ cross (S.corner ((i + 1) % S.m) - S.corner i) (x - S.corner i) := by
  obtain ⟨⟨hD, he, _⟩, _, h2, h3, _⟩ := hS
  have her : (0 : ℝ) < S.e := by exact_mod_cast he
  have hDr : (0 : ℝ) < S.D := by exact_mod_cast hD
  set E := sub (S.pt ((i + 1) % S.m)) (S.pt i) with hE
  have h := h3 i hi
  have c0 : crR (cw E) (S.n i) = 0 := by rw [← crP_sub, h.1, sub_self]
  have c1 : 0 < (cw E).x * (S.n i).x + (cw E).y * (S.n i).y := by
    rw [← dtP_sub, sub_pos, Nat.cast_lt]; exact h.2
  have ex : (cw E).x = E.y := rfl
  have ey : (cw E).y = -E.x := by simp only [cw, V.x, V.y]; ring
  rw [crR, ex, ey] at c0
  rw [ex, ey] at c1
  have hnn : 0 < (S.n i).x ^ 2 + (S.n i).y ^ 2 := by
    rcases eq_or_ne (S.n i).x 0 with h0 | h0
    · rcases eq_or_ne (S.n i).y 0 with h0' | h0'
      · rw [h0, h0'] at c1; simp at c1
      · positivity
    · positivity
  have hv : (S.D : ℝ) * dot (S.n i) (S.corner i) = S.c i := by
    have h4 := side_value he i i
    have h5 : (S.D : ℝ) * dtP (S.n i) (S.pt i) = S.c i * S.e + S.D * dtN (S.n i) (S.pt i) := by
      exact_mod_cast h2 i hi
    have h6 : (S.D : ℝ) * dot (S.n i) (S.corner i) * S.e = S.c i * S.e := by rw [h4, h5]; ring
    exact mul_right_cancel₀ her.ne' h6
  have hle : dot (S.n i) x ≤ dot (S.n i) (S.corner i) :=
    le_of_mul_le_mul_left (by rw [hv]; exact hx i hi) hDr
  have hce : cross (S.corner ((i + 1) % S.m) - S.corner i) (x - S.corner i) =
      (E.x * (x.im - (S.corner i).im) - E.y * (x.re - (S.corner i).re)) / S.e := by
    simp only [cross_apply, Complex.sub_re, Complex.sub_im, hE, sub_x, sub_y]
    simp only [corner]; field_simp
  rw [hce]
  refine div_nonneg ?_ her.le
  have hid : ((S.n i).x ^ 2 + (S.n i).y ^ 2) *
      (E.x * (x.im - (S.corner i).im) - E.y * (x.re - (S.corner i).re)) =
      (E.y * (S.n i).x + -E.x * (S.n i).y) * (dot (S.n i) (S.corner i) - dot (S.n i) x) := by
    simp only [dot]
    linear_combination ((S.n i).x * (x.im - (S.corner i).im) -
      (S.n i).y * (x.re - (S.corner i).re)) * c0
  have : 0 ≤ ((S.n i).x ^ 2 + (S.n i).y ^ 2) *
      (E.x * (x.im - (S.corner i).im) - E.y * (x.re - (S.corner i).re)) := by
    rw [hid]; exact mul_nonneg c1.le (sub_nonneg.mpr hle)
  exact nonneg_of_mul_nonneg_right this hnn

theorem corner_mem (hS : S.OK) {j : ℕ} (hj : j < S.m) : S.corner j ∈ S.K := by
  obtain ⟨⟨hD, he, _⟩, h1, _⟩ := hS
  intro i hi
  have her : (0 : ℝ) < S.e := by exact_mod_cast he
  refine le_of_mul_le_mul_right ?_ her
  rw [side_value he]
  have : (S.D : ℝ) * dtP (S.n i) (S.pt j) ≤ S.c i * S.e + S.D * dtN (S.n i) (S.pt j) := by
    exact_mod_cast h1 i hi j hj
  linarith

theorem isFan (hS : S.OK) : IsFan S.K S.corner (S.m - 2) := by
  have hm : 3 ≤ S.m := hS.1.2.2
  refine ⟨by omega, K_convex, fun i hi => corner_mem hS (by omega), ?_, ?_, ?_⟩
  · intro x hx i hi
    have := side_cross hS hx (i := i) (by omega)
    rwa [Nat.mod_eq_of_lt (by omega)] at this
  · intro x hx
    have := side_cross hS hx (i := S.m - 1) (by omega)
    rw [show S.m - 1 + 1 = S.m by omega, Nat.mod_self] at this
    rw [show S.m - 2 + 1 = S.m - 1 by omega]
    simp only [cross_apply, Complex.sub_re, Complex.sub_im] at this ⊢
    linarith
  · intro a b ha hab hb
    obtain ⟨⟨_, he, _⟩, _, _, _, h4, _⟩ := hS
    rw [cross_corner he]
    have her : (0 : ℝ) < S.e := by exact_mod_cast he
    refine div_pos ?_ (by positivity)
    rw [← crP_sub, sub_pos, Nat.cast_lt]
    exact h4 b (by omega) a hab ha

theorem K_compact (hS : S.OK) : IsCompact S.K := (isFan hS).compact

theorem K_unitSegment (hS : S.OK) : ContainsUnitSegment S.K := by
  obtain ⟨hi, hj, h⟩ := hS.2.2.2.2.2.1
  set i := S.far.1
  set j := S.far.2
  have he : 0 < S.e := hS.1.2.1
  have her : (0 : ℝ) < S.e := by exact_mod_cast he
  refine containsUnitSegment_of_dist_ge_one K_convex (corner_mem hS hi) (corner_mem hS hj) ?_
  have h' : (S.e : ℝ) * S.e + dtN (sub (S.pt i) (S.pt j)) (sub (S.pt i) (S.pt j)) ≤
    dtP (sub (S.pt i) (S.pt j)) (sub (S.pt i) (S.pt j)) := by exact_mod_cast h
  have h2 := dtP_sub (sub (S.pt i) (S.pt j)) (sub (S.pt i) (S.pt j))
  rw [sub_x, sub_y] at h2
  refine (sq_le_sq₀ zero_le_one dist_nonneg).mp ?_
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp only [corner, Complex.sub_re, Complex.sub_im]
  rw [← sub_div, ← sub_div, div_mul_div_comm, div_mul_div_comm, ← add_div,
    le_div_iff₀ (by positivity)]
  linarith

/-- The area is given by the corners. -/
theorem K_volume (hS : S.OK) : volume S.K = ENNReal.ofReal (∑ j ∈ Icc 1 (S.m - 2),
    crR (sub (S.pt j) (S.pt 0)) (sub (S.pt (j + 1)) (S.pt 0)) / (S.e * S.e) / 2) := by
  rw [(isFan hS).volume]
  simp only [cross_corner hS.1.2.1]

/-- `f 1 + … + f k` -/
def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => total f k + f (k + 1)

theorem total_eq (f : ℕ → ℕ) (k : ℕ) : total f k = ∑ j ∈ Icc 1 k, f j := by
  induction k with
  | zero => simp [total]
  | succ k ih => rw [total, ih, sum_Icc_succ_top (by omega)]

/-- The area is `a / b` if one equation between whole numbers holds. -/
theorem K_area (hS : S.OK) (a b : ℕ) (hb : 0 < b)
    (h : b * total (fun j => crP (sub (S.pt j) (S.pt 0)) (sub (S.pt (j + 1)) (S.pt 0))) (S.m - 2) =
      2 * a * (S.e * S.e) +
      b * total (fun j => crN (sub (S.pt j) (S.pt 0)) (sub (S.pt (j + 1)) (S.pt 0))) (S.m - 2)) :
    volume S.K = ENNReal.ofReal (a / b) := by
  rw [K_volume hS]
  congr 1
  have her : (0 : ℝ) < S.e := by exact_mod_cast hS.1.2.1
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  rw [← sum_div, ← sum_div]
  simp only [← crP_sub, sum_sub_distrib]
  rw [total_eq, total_eq] at h
  have h' := congrArg (Nat.cast (R := ℝ)) h
  push_cast at h'
  rw [div_div, div_eq_div_iff (by positivity) hbr.ne']
  linear_combination h'

/-! ## Balanced sets of sides -/

section Escape

variable (W : NormalizedWitness S.K)

theorem hv_mul (k : ℕ) (u v : V) (hx : v.x = k * u.x) (hy : v.y = k * u.y) :
    hv W v = k * hv W u := by
  have hd (p : Plane) : dot v p = k * dot u p := by simp only [dot, hx, hy]; ring
  apply le_antisymm
  · rw [hv, hd]; exact mul_le_mul_of_nonneg_left (dot_le W u _) (Nat.cast_nonneg _)
  · rw [hv, ← hd]; exact dot_le W v _

theorem escapes (hS : S.OK) : Escapes W S.D S.B := by
  intro R hR
  by_contra hno
  push Not at hno
  obtain ⟨⟨hD, _, _⟩, _, _, _, _, _, hT, hH⟩ := hS
  have hDr : (0 : ℝ) < S.D := by exact_mod_cast hD
  simp only [Rot.ok, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.add_eq, Nat.mul_eq] at hR
  replace hR := hR.1
  have hr : (0 : ℝ) < R.r := by exact_mod_cast hR.1
  have hcs : R.m.x * R.m.x + R.m.y * R.m.y = R.r * R.r := by
    rw [← dtP_sub, hR.2]; push_cast; ring
  let b : ℕ → ℝ := fun i => S.c i / S.D - hv W (R.ap (S.n i)) / R.r
  have hbal : ∀ t ∈ S.T, 0 ≤ t.p * b t.i + t.q * b t.j + t.r * b t.l := by
    intro t ht
    obtain ⟨k, hk, hkt⟩ := List.getElem_of_mem ht
    have hkB : k < S.B.length := by simpa [Shape.B] using hk
    have h1 := hno k hkB
    have hBk : brAt S.B k = S.br t := by
      rw [brAt, nth_getElem _ _ _ hkB]; simp [Shape.B, hkt]
    have hs (a i : ℕ) : hv W (R.ap (mul a (S.n i))) = a * hv W (R.ap (S.n i)) :=
      hv_mul W a _ _ (by simp only [Rot.ap_x, mul_x, mul_y]; ring)
        (by simp only [Rot.ap_y, mul_x, mul_y]; ring)
    rw [hBk] at h1
    simp only [br, sumH, hs] at h1
    push_cast at h1
    have h2 : t.p * b t.i + t.q * b t.j + t.r * b t.l =
        (R.r * (t.p * S.c t.i + t.q * S.c t.j + t.r * S.c t.l) - S.D * (t.p * hv W (R.ap (S.n t.i)) +
          t.q * hv W (R.ap (S.n t.j)) + t.r * hv W (R.ap (S.n t.l)))) / (S.D * R.r) := by
      simp only [b]; field_simp; ring
    rw [h2]
    exact div_nonneg (sub_nonneg.mpr h1) (by positivity)
  obtain ⟨t, ht⟩ := halfplanes_meet (m := S.m) S.n b (by
    intro i j l hi hj hl hij hjl
    rcases hH l hl j (by omega) i (by omega) with ⟨d, _, h1, h2, h3⟩ | ⟨T, hTm, rfl, rfl, rfl⟩
    · have conv (i : ℕ) (h : S.opens i d) : (S.n i).x * d.x + (S.n i).y * d.y < 0 := by
        rw [← dtP_sub, sub_neg, Nat.cast_lt]; exact h
      exact meet_of_dir (conv _ h1) (conv _ h2) (conv _ h3) _ _ _
    · obtain ⟨_, _, _, h1, h2, h3, h4⟩ := hT T hTm
      have h3' : (T.p * (S.n T.i).a + T.q * (S.n T.j).a + T.r * (S.n T.l).a : ℝ) =
        T.p * (S.n T.i).b + T.q * (S.n T.j).b + T.r * (S.n T.l).b := by exact_mod_cast h3
      have h4' : (T.p * (S.n T.i).c + T.q * (S.n T.j).c + T.r * (S.n T.l).c : ℝ) =
        T.p * (S.n T.i).d + T.q * (S.n T.j).d + T.r * (S.n T.l).d := by exact_mod_cast h4
      refine meet_of_balance (p := T.p) (q := T.q) (r := T.r) (by exact_mod_cast h1) ?_ ?_ ?_
        (hbal T hTm)
      · rw [← crP_sub, sub_ne_zero]; exact_mod_cast h2
      · simp only [V.x]; linarith
      · simp only [V.y]; linarith)
  -- the rigid motion that puts the polygon of the curve inside
  apply W.uncovered
  let u : Plane := ⟨R.m.x / R.r, -R.m.y / R.r⟩
  have hu : ‖u‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [u]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, neg_mul_neg, hcs]
    field_simp
  refine ⟨rigidMotionOf u hu 0 t, isRigidMotion_rigidMotionOf u hu 0 t, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ i hi
  rw [rigidMotionOf_apply, sub_zero]
  have h1 : dot (S.n i) (u * x + t) = dot (R.ap (S.n i)) x / R.r + dot (S.n i) t := by
    simp only [dot, u, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Rot.ap_x,
      Rot.ap_y]
    field_simp; ring
  have hne : W.vertices.Nonempty := by
    rw [← W.path.range_eq]; exact Set.range_nonempty _
  have h2 : dot (R.ap (S.n i)) x ≤ hv W (R.ap (S.n i)) := by
    rw [← hull_support, ← inner_pl]
    exact le_support (W.finite.isCompact_convexHull (𝕜 := ℝ)) hx _
  have h3 := ht i hi
  have h4 : dot (R.ap (S.n i)) x / R.r ≤ hv W (R.ap (S.n i)) / R.r := by gcongr
  have h5 : dot (S.n i) (u * x + t) ≤ S.c i / S.D := by rw [h1]; simp only [b] at h3; linarith
  rw [le_div_iff₀ hDr] at h5
  linarith

end Escape

/-- A checked case tree shows that the polygon covers every curve of length one. -/
theorem covers (hS : S.OK) (h : ∀ W : NormalizedWitness S.K, Holds W S.D S.B none [] []) :
    IsConvexRigidUniversalCover S.K := by
  refine ⟨K_convex, fun γ hγ => ?_⟩
  by_contra hmiss
  obtain ⟨W⟩ := normalized_witness_exists (K_compact hS) K_convex (K_unitSegment hS) hγ hmiss
  exact h W (escapes W hS) (by simp) (by simp)

end Shape

end

end MoserWorm.Polygon

end
