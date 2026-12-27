module

public import MoserPolygon.Long
import Mathlib.Tactic
-- Modified by Michael King, 2026: ite_eq_left/ite_eq_right renamed to if_pos/if_neg for Lean 4.33.1. See NOTICE.

/-! # Adding inequalities -/

@[expose] public section

open Finset MoserWorm MoserWorm.UpperBound

namespace MoserWorm.Polygon

noncomputable section

/-! ## Contacts of a witness -/

section Contacts

variable {K : Set Plane} (W : NormalizedWitness K)

open Classical in
/-- The contact of a label. -/
def ct (u : V) : Fin (W.path.edges + 1) :=
  if u = ⟨0, 0, 0, 1⟩ then W.polygon.base
  else if u = ⟨0, 0, 0, 2⟩ then W.polygon.tip
  else if u = ⟨0, 0, 1, 0⟩ then W.top
  else (W.polygon.exists_support u.pl).choose

theorem ct_minus : ct W ⟨0, 0, 0, 1⟩ = W.polygon.base := by simp [ct]
theorem ct_plus : ct W ⟨0, 0, 0, 2⟩ = W.polygon.tip := by simp [ct]
theorem ct_top : ct W ⟨0, 0, 1, 0⟩ = W.top := by simp [ct]

theorem ct_supports (u : V) : W.polygon.Supports u.pl (ct W u) := by
  unfold ct
  split_ifs with h1 h2 h3
  · subst h1; intro j
    have := W.polygon.nonneg j
    have h0 : (W.polygon.vertex W.polygon.base).im = 0 := by rw [W.polygon.base_zero]; rfl
    simp only [V.pl, V.x, V.y, h0]; push_cast; linarith
  · subst h2; intro j
    have := W.polygon.nonneg j
    simp only [V.pl, V.x, V.y, W.polygon.tip_im]; push_cast; linarith
  · subst h3; intro j
    have := W.top_max j
    simp only [V.pl, V.x, V.y]; push_cast; linarith
  · exact (W.polygon.exists_support u.pl).choose_spec

/-- The contact point. -/
def cp (u : V) : Plane := W.polygon.vertex (ct W u)

theorem dot_le (u : V) (i : Fin (W.path.edges + 1)) :
    dot u (W.polygon.vertex i) ≤ dot u (cp W u) := ct_supports W u i

/-- The support value in direction `u`. -/
def hv (u : V) : ℝ := dot u (cp W u)

theorem hull_support (u : V) : support (convexHull ℝ W.vertices) u.pl = hv W u := by
  have hr : Set.range W.polygon.vertex = W.vertices := by
    refine Eq.trans ?_ W.path.range_eq
    congr 1; funext i; exact (W.vertex_eq i).symm
  have hne : W.vertices.Nonempty := hr ▸ Set.range_nonempty _
  have hC : IsCompact (convexHull ℝ W.vertices) := W.finite.isCompact_convexHull (𝕜 := ℝ)
  apply le_antisymm
  · rw [support_le_iff hC hne.convexHull]
    intro x hx
    have hs : W.vertices ⊆ {x | inner ℝ u.pl x ≤ hv W u} := by
      rw [← hr]
      rintro _ ⟨i, rfl⟩
      change inner ℝ u.pl _ ≤ _
      rw [inner_pl]; exact dot_le W u i
    have hc : Convex ℝ {x : Plane | inner ℝ u.pl x ≤ hv W u} :=
      convex_halfSpace_le ⟨fun a b => inner_add_right _ _ _, fun c a => inner_smul_right _ _ _⟩ _
    exact convexHull_min hs hc hx
  · rw [hv, ← inner_pl]
    refine le_support hC (subset_convexHull ℝ _ ?_) _
    rw [← hr]; exact ⟨_, rfl⟩

/-- A contact of `u` is also a contact of every multiple of `u`. -/
theorem mul_value {x u : V} (g : ℕ) (h1 : x.x = g * u.x) (h2 : x.y = g * u.y) :
    dot x (cp W u) = hv W x := by
  have hrel (p : Plane) : dot x p = g * dot u p := by simp only [dot, h1, h2]; ring
  apply le_antisymm (dot_le W x _)
  change dot x (cp W x) ≤ dot x (cp W u)
  rw [hrel, hrel]
  exact mul_le_mul_of_nonneg_left (dot_le W u _) (Nat.cast_nonneg _)

theorem hv_congr {u v : V} (hx : u.x = v.x) (hy : u.y = v.y) : hv W u = hv W v := by
  have : u.pl = v.pl := by simp only [V.pl, hx, hy]
  rw [← hull_support, ← hull_support, this]

/-- The place of a contact on the path. -/
def rk (u : V) : ℕ := (ct W u).val

theorem rk_le (u : V) : rk W u ≤ W.path.edges := by
  have := (ct W u).isLt
  simp only [rk]; omega

end Contacts

/-! ## The state of a sum of inequalities -/

/-- `∑ force · contact`, where `g` and `s` hold the partial sums of `x` and of `x + y`, up to
a constant -/
def ev (P : ℕ → Plane) (n : ℕ) (g s : ℕ → ℕ) : ℝ :=
  ∑ c ∈ range n, (((g (c + 1) : ℝ) - g c) * (P c).re +
    (((s (c + 1) : ℝ) - s c) - ((g (c + 1) : ℝ) - g c)) * (P c).im)

/-- the force with the positive part `p` and the negative part `m`, times `q` -/
def dt (p m : ℕ) (q : Plane) : ℝ :=
  ((lo p : ℝ) - lo m) * q.re + (((hi p : ℝ) - hi m) - (lo p - lo m)) * q.im

theorem dt_un (u : ℕ) (q : Plane) : dt (pos u) (ngt u) q = dot (un u) q := by
  rw [dt, dot, un_x, un_y]
theorem dt_swap (p m : ℕ) (q : Plane) : dt m p q = -dt p m q := by
  simp only [dt]; ring

/-- The number `Z` stands for a true inequality `E ≤ D ∑ force · contact`. -/
def State (P : ℕ → Plane) (D Z : ℕ) (E : ℝ) : Prop :=
  ∃ (j : ℕ) (g s : ℕ → ℕ), Z = j + fld * pack (fun k => g k + hlf * s k) 66 ∧
    j ≤ 4096 * (g 65 + hlf * s 65) ∧ (∀ k < 66, g k ≤ s 65 ∧ s k ≤ s 65) ∧ E ≤ D * ev P 64 g s

variable {P : ℕ → Plane} {D Z : ℕ} {E : ℝ}

theorem State.zero : State P D 0 0 :=
  ⟨0, fun _ => 0, fun _ => 0, by simp [pack], by simp, fun _ _ => by simp, by simp [ev]⟩

theorem State.mono {E' : ℝ} (h : State P D Z E) (hE : E' ≤ E) : State P D Z E' := by
  obtain ⟨j, g, s, h1, h2, h3, h4⟩ := h
  exact ⟨j, g, s, h1, h2, h3, hE.trans h4⟩

theorem State.add (h : State P D Z E) {z : ℕ} (hz : z < 64) (w p m : ℕ)
    (hf : lo p + lo m ≤ hi p + hi m) :
    State P D (Z + w * (p * aft z + m * bef z)) (E + w * (D * dt p m (P z))) := by
  obtain ⟨j, g, s, h1, h2, h3, h4⟩ := h
  have a65 : aftF z 65 = 1 := by rw [aftF, if_pos (by omega)]
  have b65 : befF z 65 = 1 := by simp [befF]
  have a1 (k : ℕ) : aftF z k ≤ 1 := by rw [aftF]; split_ifs <;> simp
  have b1 (k : ℕ) : befF z k ≤ 1 := by rw [befF]; split_ifs <;> simp
  refine ⟨j + w * (p * (z + 1) + m * (64 * (z + 1))),
    fun k => g k + w * (lo p * aftF z k + lo m * befF z k),
    fun k => s k + w * (hi p * aftF z k + hi m * befF z k), ?_, ?_, ?_, ?_⟩
  · have : pack (fun k => (g k + w * (lo p * aftF z k + lo m * befF z k)) +
        hlf * (s k + w * (hi p * aftF z k + hi m * befF z k))) 66 =
        pack (fun k => g k + hlf * s k) 66 + w * (p * pack (aftF z) 66 + m * pack (befF z) 66) := by
      rw [← pack_mul, ← pack_mul, ← pack_add, ← pack_mul, ← pack_add]
      refine pack_congr fun k _ => ?_
      conv_rhs => rw [← lo_hi p, ← lo_hi m]
      ring
    rw [this, h1, aft_eq z hz, bef_eq z hz]; ring
  · simp only [a65, b65, mul_one]
    have e1 : p * (z + 1) + m * (64 * (z + 1)) ≤ 4096 * (p + m) := by
      calc _ ≤ p * 4096 + m * 4096 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ (by omega))
        _ = _ := by ring
    have e2 : p + m = (lo p + lo m) + hlf * (hi p + hi m) := by
      conv_lhs => rw [← lo_hi p, ← lo_hi m]
      ring
    calc _ ≤ 4096 * (g 65 + hlf * s 65) + w * (4096 * (p + m)) :=
          Nat.add_le_add h2 (Nat.mul_le_mul_left _ e1)
      _ = _ := by rw [e2]; ring
  · intro k hk
    simp only [a65, b65, mul_one]
    have e1 : lo p * aftF z k + lo m * befF z k ≤ lo p + lo m := by
      calc _ ≤ lo p * 1 + lo m * 1 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (a1 k)) (Nat.mul_le_mul_left _ (b1 k))
        _ = _ := by ring
    have e2 : hi p * aftF z k + hi m * befF z k ≤ hi p + hi m := by
      calc _ ≤ hi p * 1 + hi m * 1 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ (a1 k)) (Nat.mul_le_mul_left _ (b1 k))
        _ = _ := by ring
    exact ⟨Nat.add_le_add (h3 k hk).1 (Nat.mul_le_mul_left _ (e1.trans hf)),
      Nat.add_le_add (h3 k hk).2 (Nat.mul_le_mul_left _ e2)⟩
  · have hs (c : ℕ) (hc : c < 64) : ((aftF z (c + 1) : ℝ) - aftF z c = if c = z then 1 else 0) ∧
        ((befF z (c + 1) : ℝ) - befF z c = -if c = z then 1 else 0) := by
      simp only [aftF, befF]
      constructor <;> split_ifs <;> first | omega | norm_num
    have key : ev P 64 (fun k => g k + w * (lo p * aftF z k + lo m * befF z k))
        (fun k => s k + w * (hi p * aftF z k + hi m * befF z k)) = ev P 64 g s + w * dt p m (P z) := by
      have : w * dt p m (P z) = ∑ c ∈ range 64, (if c = z then w * dt p m (P c) else 0) := by
        rw [sum_ite_eq' (range 64) z (fun c => w * dt p m (P c)),
          if_pos (Finset.mem_range.mpr hz)]
      rw [this, ev, ev, ← sum_add_distrib]
      refine sum_congr rfl fun c hc => ?_
      obtain ⟨e1, e2⟩ := hs c (Finset.mem_range.mp hc)
      have e3 : (if c = z then w * dt p m (P c) else 0) = (w : ℝ) * ((((lo p : ℝ) * (aftF z (c + 1) - aftF z c) +
          lo m * (befF z (c + 1) - befF z c))) * (P c).re + (((hi p : ℝ) * (aftF z (c + 1) - aftF z c) +
          hi m * (befF z (c + 1) - befF z c)) - ((lo p : ℝ) * (aftF z (c + 1) - aftF z c) +
          lo m * (befF z (c + 1) - befF z c))) * (P c).im) := by
        rw [e1, e2, dt]; split_ifs <;> ring
      rw [e3]; push_cast; ring
    rw [key]
    linarith

/-! ## The sums of the checker -/

theorem gd_small {z : ℕ} (h : z < 64) : gd z = 1 := by
  change 1 - z / 64 = 1
  rw [Nat.div_eq_of_lt h]
theorem gd_big {z : ℕ} (h : 64 ≤ z) : gd z = 0 := by
  change 1 - z / 64 = 0
  have := Nat.div_pos h (by norm_num)
  omega

section Rows

variable {K : Set Plane} (W : NormalizedWitness K) (A : ℕ)

/-- The contact points of the labels in `A`. -/
def pt (z : ℕ) : Plane := cp W (un (lbl A z))

variable (hA : ∀ z, Fit (lbl A z))
include hA

theorem supT_spec (h : State (pt W A) D Z E) (i j w : ℕ) :
    State (pt W A) D (supT (lbl A i) i j w + Z) E := by
  by_cases hij : i < 64 ∧ j < 64
  swap
  · have : gd i * gd j = 0 := by
      rcases not_and_or.mp hij with hi | hj
      · rw [gd_big (not_lt.mp hi), zero_mul]
      · rw [gd_big (not_lt.mp hj), mul_zero]
    have e : supT (lbl A i) i j w = 0 := by
      simp only [supT, Nat.mul_eq]
      rw [this, mul_zero, zero_mul]
    rwa [e, zero_add]
  have hf := hA i
  have h1 := (h.add hij.1 w (pos (lbl A i)) (ngt (lbl A i)) hf).add hij.2 w (ngt (lbl A i)) (pos (lbl A i))
    (by rw [Fit] at hf; omega)
  have e1 : supT (lbl A i) i j w + Z =
      Z + w * (pos (lbl A i) * aft i + ngt (lbl A i) * bef i) +
        w * (ngt (lbl A i) * aft j + pos (lbl A i) * bef j) := by
    simp only [supT, Nat.add_eq, Nat.mul_eq]
    rw [gd_small hij.1, gd_small hij.2]; ring
  rw [e1]
  refine h1.mono ?_
  rw [dt_swap (pos (lbl A i)) (ngt (lbl A i)), dt_un, dt_un]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (dot_le W (un (lbl A i))
    (ct W (un (lbl A j)))) (Nat.cast_nonneg (α := ℝ) D)) (Nat.cast_nonneg (α := ℝ) w)
  change _ ≤ (w : ℝ) * (D * dot (un (lbl A i)) (pt W A i)) at this
  change (w : ℝ) * (D * dot (un (lbl A i)) (pt W A j)) ≤ _ at this
  linarith

theorem supAll_spec (l : List Sup) (h : State (pt W A) D Z E) :
    State (pt W A) D (supAll A l + Z) E := by
  induction l with
  | nil =>
    have : supAll A [] + Z = Z := zero_add Z
    rwa [this]
  | cons s l ih =>
    obtain ⟨i, j, w⟩ := s
    have e : supAll A (⟨i, j, w⟩ :: l) + Z = supT (lbl A i) i j w + (supAll A l + Z) :=
      Nat.add_assoc _ _ _
    rw [e]
    exact supT_spec W A hA ih i j w

omit hA in
/-- One row for the contacts `x`, `y`, `z`, where `F` stands for the force on one contact. -/
theorem three (h : State (pt W A) D Z E) {p q : ℕ → ℕ} (a b c x y z w : ℕ)
    (hf : ∀ u ∈ [a, b, c], lo (p u) + lo (q u) ≤ hi (p u) + hi (q u))
    (hx : x < 64) (hy : y < 64) (hz : z < 64) :
    State (pt W A) D (Z + w * ((p a * aft x + q a * bef x) + ((p b * aft y + q b * bef y) +
      (p c * aft z + q c * bef z)))) (E + w * (D * (dt (p a) (q a) (pt W A x) +
        dt (p b) (q b) (pt W A y) + dt (p c) (q c) (pt W A z)))) := by
  have h1 := ((h.add hx w (p a) (q a) (hf a (by simp))).add hy w (p b) (q b) (hf b (by simp))).add
    hz w (p c) (q c) (hf c (by simp))
  have e : Z + w * (p a * aft x + q a * bef x) + w * (p b * aft y + q b * bef y) +
      w * (p c * aft z + q c * bef z) = Z + w * ((p a * aft x + q a * bef x) +
        ((p b * aft y + q b * bef y) + (p c * aft z + q c * bef z))) := by ring
  rw [e] at h1
  exact h1.mono (by linarith)

end Rows

end

end MoserWorm.Polygon

end
