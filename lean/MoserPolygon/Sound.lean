module

public import MoserPolygon.Length
import Mathlib.Tactic
-- Modified by Michael King, 2026: ite_eq_left/ite_eq_right renamed to if_pos/if_neg for Lean 4.33.1. See NOTICE.

/-!
# Why a checked case tree is a proof

A curve that does not fit gives a `NormalizedWitness` (file `FiniteArcReduction`): a
convex polygon whose corners are visited by a shortest path of length at most one.
Every label gets a contact, which is a corner that is farthest in its direction.
-/

@[expose] public section

open Finset MoserWorm MoserWorm.UpperBound

namespace MoserWorm.Polygon

noncomputable section

/-! ## The visited contacts form an interval -/

theorem prefix_cases {kR kL : ℕ} (t : ContactIndex kR kL → ℕ)
    (hprefix : ∀ r, IsBoundaryInterval (completedPrefix t r))
    (hminus : t (floorMinus kR kL) < t (topIndex kR kL))
    (hplus : t (topIndex kR kL) < t (floorPlus kR kL)) (r : ℕ) :
    (∃ lo hi, kR + 3 ≤ lo ∧ lo ≤ hi ∧ hi ≤ kR + kL + 3 ∧
      ∀ x : ContactIndex kR kL, t x ≤ r ↔ lo ≤ x.val ∧ x.val < hi) ∨
    (∃ lo hi, 1 ≤ lo ∧ lo ≤ hi ∧ (hi ≤ kR + 2 ∨ lo = 1 ∧ hi ≤ kR + kL + 3) ∧
      ∀ x : ContactIndex kR kL, r < t x ↔ lo ≤ x.val ∧ x.val < hi) := by
  obtain ⟨p, q, hp, hq, hsR, hsL⟩ := exists_contact_split t hprefix hminus hplus
  obtain ⟨hR, hL⟩ := contact_rank_bounds t hprefix hminus hplus
  have hm (x : ContactIndex kR kL) : x ∈ completedPrefix t r ↔ t x ≤ r := Iff.rfl
  by_cases hne : (completedPrefix t r).Nonempty
  swap
  · refine Or.inl ⟨kR + 3, kR + 3, le_rfl, le_rfl, by omega, fun x => ?_⟩
    constructor
    · intro h; exact absurd ⟨x, h⟩ hne
    · intro h; omega
  by_cases hpr : (completedPrefix t r)ᶜ.Nonempty
  swap
  · refine Or.inr ⟨1, 1, le_rfl, le_rfl, Or.inl (by omega), fun x => ?_⟩
    constructor
    · intro h; exact absurd ⟨x, fun hx => absurd ((hm x).mp hx) (by omega)⟩ hpr
    · intro h; omega
  have hfour := completedPrefix_four_families t hprefix hminus hplus (p := p) (q := q)
    (pLo := 0) (pHi := kR) (qLo := 0) (qHi := kL) hp hq (Nat.zero_le _) hp (Nat.zero_le _) hq
    hsR hsL r hne hpr
  have v0 : (floorMinus kR kL).val = 0 := rfl
  have v1 : (floorPlus kR kL).val = 1 := rfl
  have vt : (topIndex kR kL).val = kR + 2 := rfl
  rcases hfour with h | h
  · have hS (x : ContactIndex kR kL) := (hm x).symm
    rcases h with ⟨a, b, ha, hab, hb, he⟩ | ⟨j, hj, he⟩ | ⟨s, _, hs, he⟩ | ⟨a, b, hab, hb, he⟩
    · refine Or.inl ⟨kR + 3 + a, kR + 3 + b, by omega, by omega, by omega, fun x => ?_⟩
      rw [hS, he]; rfl
    · refine Or.inr ⟨1, kR + 3 + j, le_rfl, by omega, Or.inr ⟨rfl, by omega⟩, fun x => ?_⟩
      rw [← not_le, hS, he]
      change ¬(x.val = 0 ∨ kR + 3 + j ≤ x.val) ↔ _
      omega
    · exfalso
      have h1 : t (floorPlus kR kL) ≤ r := by
        rw [hS, he]; exact Or.inl v1
      have h0 : ¬ t (floorMinus kR kL) ≤ r := by
        rw [hS, he]; change ¬((floorMinus kR kL).val = 1 ∨ 2 ≤ (floorMinus kR kL).val ∧ _); omega
      omega
    · exfalso
      obtain ⟨x, hx⟩ := hne
      have hx' : 2 + a ≤ x.val ∧ x.val < 2 + b := by rw [he] at hx; exact hx
      have hxr : t x ≤ r := (hm x).mp hx
      have hge := hR ⟨x.val - 2, by omega⟩
      have hxe : rightIndex kL (⟨x.val - 2, by omega⟩ : Fin kR) = x :=
        Fin.ext (by change x.val - 2 + 2 = x.val; omega)
      rw [hxe] at hge
      have htop : t (topIndex kR kL) ≤ r := hge.trans hxr
      rw [hS, he] at htop
      have : 2 + a ≤ (topIndex kR kL).val ∧ (topIndex kR kL).val < 2 + b := htop
      omega
  · have hS (x : ContactIndex kR kL) : r < t x ↔ x ∈ (completedPrefix t r)ᶜ := by
      rw [Set.mem_compl_iff, hm, not_le]
    rcases h with ⟨a, b, ha, hab, hb, he⟩ | ⟨j, hj, he⟩ | ⟨s, _, hs, he⟩ | ⟨a, b, hab, hb, he⟩
    · exfalso
      obtain ⟨x, hx⟩ := hpr
      have hx' : kR + 3 + a ≤ x.val ∧ x.val < kR + 3 + b := by rw [he] at hx; exact hx
      have hxr : r < t x := (hS x).mpr hx
      have hle := hL ⟨x.val - (kR + 3), by omega⟩
      have hxe : leftIndex kR (⟨x.val - (kR + 3), by omega⟩ : Fin kL) = x :=
        Fin.ext (by change kR + 3 + (x.val - (kR + 3)) = x.val; omega)
      rw [hxe] at hle
      have htop : r < t (topIndex kR kL) := hxr.trans_le hle
      rw [hS, he] at htop
      have : kR + 3 + a ≤ (topIndex kR kL).val ∧ (topIndex kR kL).val < kR + 3 + b := htop
      omega
    · exfalso
      have h0 : r < t (floorMinus kR kL) := by
        rw [hS, he]; exact Or.inl v0
      have h1 : ¬ r < t (floorPlus kR kL) := by
        rw [hS, he]; change ¬((floorPlus kR kL).val = 0 ∨ _ ≤ (floorPlus kR kL).val); omega
      omega
    · refine Or.inr ⟨1, 2 + s, le_rfl, by omega, Or.inl (by omega), fun x => ?_⟩
      rw [hS, he]
      change (x.val = 1 ∨ 2 ≤ x.val ∧ x.val < 2 + s) ↔ _
      omega
    · refine Or.inr ⟨2 + a, 2 + b, by omega, by omega, Or.inl (by omega), fun x => ?_⟩
      rw [hS, he]; rfl

section Witness

variable {K : Set Plane} (W : NormalizedWitness K)

/-- At each moment the visited contacts, or the others, form an interval. -/
theorem visited_interval {R L : List ℕ} (hR : Turns 1 (R.map un)) (hL : Turns (-1) (L.map un)) (r : ℕ) :
    let t : ContactIndex R.length L.length → ℕ := fun c => rk W (un (nth (labs R L) 0 c.val))
    (∃ lo hi, R.length + 3 ≤ lo ∧ lo ≤ hi ∧ hi ≤ R.length + L.length + 3 ∧
      ∀ x, t x ≤ r ↔ lo ≤ x.val ∧ x.val < hi) ∨
    (∃ lo hi, 1 ≤ lo ∧ lo ≤ hi ∧ (hi ≤ R.length + 2 ∨ lo = 1 ∧ hi ≤ R.length + L.length + 3) ∧
      ∀ x, r < t x ↔ lo ≤ x.val ∧ x.val < hi) := by
  intro t
  have fR : ∀ v ∈ R, 0 < (un v).x := fun v hv => by simpa using hR.1 _ (List.mem_map_of_mem hv)
  have fL : ∀ v ∈ L, (un v).x < 0 := fun v hv => by
    have := hL.1 _ (List.mem_map_of_mem (f := un) hv); linarith
  have pR := List.pairwise_map.mp hR.2
  have pL := List.pairwise_map.mp hL.2
  let contact : ContactIndex R.length L.length → Fin (W.path.edges + 1) :=
    fun c => ct W (un (nth (labs R L) 0 c.val))
  have c0 : contact (floorMinus _ _) = W.polygon.base := by
    change ct W (un (nth (labs R L) 0 0)) = _
    rw [labs_zero, un_dn1]; exact ct_minus W
  have c1 : contact (floorPlus _ _) = W.polygon.tip := by
    change ct W (un (nth (labs R L) 0 1)) = _
    rw [labs_one, un_dn2]; exact ct_plus W
  have ctp : contact (topIndex _ _) = W.top := by
    change ct W (un (nth _ _ (R.length + 2))) = _
    rw [labs_top, un_top, ct_top]
  refine prefix_cases t (fun r => ?_) ?_ ?_ r
  · exact W.support_completed_prefix contact c0 c1 ctp
      (fun i => (un R[i.val]).pl) (fun j => (un L[j.val]).pl)
      (fun i => fR _ (List.getElem_mem _)) (fun j => fL _ (List.getElem_mem _))
      (fun i j hij => List.pairwise_iff_getElem.mp pR _ _ i.isLt j.isLt hij)
      (fun i j hij => List.pairwise_iff_getElem.mp pL _ _ i.isLt j.isLt hij)
      (fun i => by
        change W.polygon.Supports _ (ct W (un (nth _ _ (i.val + 2))))
        rw [labs_right _ _ _ i.isLt]; exact ct_supports W _)
      (fun j => by
        change W.polygon.Supports _ (ct W (un (nth _ _ (R.length + 3 + j.val))))
        rw [labs_left _ _ _ j.isLt]; exact ct_supports W _) r
  · change (contact _).val < (contact _).val
    rw [c0, ctp]; exact W.base_before_top
  · change (contact _).val < (contact _).val
    rw [c1, ctp]; exact W.top_before_tip

/-! ## The path is too short for the forces -/

theorem length_bound {n : ℕ} (t : ℕ → ℕ) (P : ℕ → Plane) (qx qy : ℕ → ℝ)
    (hP : ∀ k < n, P k = natExt W.path.vertex (t k)) (ht : ∀ k < n, t k ≤ W.path.edges)
    (h0 : qx n = qx 0 ∧ qy n = qy 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : ∀ j, ∃ lo hi, lo ≤ hi ∧ hi ≤ n ∧
      ((∀ k < n, t k ≤ j ↔ lo ≤ k ∧ k < hi) ∨ (∀ k < n, ¬ t k ≤ j ↔ lo ≤ k ∧ k < hi)) ∧
      (qx hi - qx lo) ^ 2 + (qy hi - qy lo) ^ 2 ≤ ρ ^ 2) :
    ∑ c ∈ range n, ((qx (c + 1) - qx c) * (P c).re + (qy (c + 1) - qy c) * (P c).im) ≤ ρ := by
  let fo (q : ℕ → ℝ) (k : ℕ) : ℝ := q (k + 1) - q k
  let f : Fin n → Plane := fun k => ⟨fo qx k.val, fo qy k.val⟩
  let v := natExt W.path.vertex
  have hre (s : Finset (Fin n)) : (∑ k ∈ s, f k).re = ∑ k ∈ s, fo qx k.val := by
    rw [Complex.re_sum]
  have him (s : Finset (Fin n)) : (∑ k ∈ s, f k).im = ∑ k ∈ s, fo qy k.val := by
    rw [Complex.im_sum]
  have htot (q : ℕ → ℝ) (h : q n = q 0) : ∑ k ∈ range n, fo q k = 0 := by
    simp only [fo]
    rw [sum_range_sub, h, sub_self]
  have hbal : ∑ k, f k = 0 := by
    apply Complex.ext
    · rw [hre, ← Finset.sum_range (fun k => fo qx k), htot qx h0.1]; rfl
    · rw [him, ← Finset.sum_range (fun k => fo qy k), htot qy h0.2]; rfl
  have hev : ∑ c ∈ range n, ((qx (c + 1) - qx c) * (P c).re + (qy (c + 1) - qy c) * (P c).im) =
      ∑ k : Fin n, inner ℝ (f k) (v (t k.val)) := by
    rw [Finset.sum_range]
    refine sum_congr rfl fun k _ => ?_
    rw [inner_plane, hP _ k.isLt]
  have hfil (g : ℕ → ℝ) (j : ℕ) : (∑ k : Fin n with t k.val ≤ j, g k.val) =
      ∑ k ∈ range n with t k ≤ j, g k := by
    rw [sum_filter, sum_filter, Finset.sum_range]
  -- the sum of the forces on an interval
  have hico (q : ℕ → ℝ) (lo hi : ℕ) (hlo : lo ≤ hi) (hhi : hi ≤ n) (Q : ℕ → Prop)
      [DecidablePred Q] (hQ : ∀ k < n, Q k ↔ lo ≤ k ∧ k < hi) :
      (∑ k ∈ range n with Q k, fo q k) = q hi - q lo := by
    have : (range n).filter Q = Ico lo hi := by
      ext k
      simp only [mem_filter, Finset.mem_range, mem_Ico]
      constructor
      · rintro ⟨hk, hq⟩; exact (hQ k hk).mp hq
      · intro hk; exact ⟨by omega, (hQ k (by omega)).mpr hk⟩
    rw [this]
    simp only [fo]
    rw [sum_Ico_sub q hlo]
  rw [hev, completed_prefix_telescope f (fun k => t k.val) v W.path.edges
    (fun k => ht _ k.isLt) hbal]
  have hstep (j : ℕ) : inner ℝ (-prefixForce f (fun k => t k.val) j) (v (j + 1) - v j) ≤
      ρ * dist (v j) (v (j + 1)) := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_neg, dist_comm, dist_eq_norm]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (sq_le_sq₀ (norm_nonneg _) hρ).mp ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : (prefixForce f (fun k => t k.val) j).re = _ := hre _
    have h2 : (prefixForce f (fun k => t k.val) j).im = _ := him _
    rw [h1, h2, hfil (fun k => fo qx k), hfil (fun k => fo qy k)]
    obtain ⟨lo, hi, a2, a3, a4, a5⟩ := hF j
    rcases a4 with a4 | a4
    · rw [hico qx lo hi a2 a3 _ a4, hico qy lo hi a2 a3 _ a4]; nlinarith
    · have hneg (q : ℕ → ℝ) (h : q n = q 0) :
          (∑ k ∈ range n with t k ≤ j, fo q k) = -(q hi - q lo) := by
        have h1 := sum_filter_add_sum_filter_not (range n) (fun k => t k ≤ j) (fo q)
        rw [htot q h, hico q lo hi a2 a3 _ a4] at h1
        linarith
      rw [hneg qx h0.1, hneg qy h0.2]; nlinarith
  calc _ ≤ ∑ j ∈ range W.path.edges, ρ * dist (v j) (v (j + 1)) := sum_le_sum fun j _ => hstep j
    _ = ρ * pathLen v W.path.edges := by rw [← mul_sum]; rfl
    _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left W.length_le hρ
    _ = ρ := mul_one ρ

/-! ## Reading the long number -/

theorem low_eq {f : ℕ → ℕ} {n : ℕ} (hn : n < 64) (hf : ∀ k < 66, f k < fld) :
    low n (pack f 66) = pack (fun k => f k % hlf) (n + 1) := by
  have h1 : (hlf - 1) * one (n + 1) = pack (fun k => if k < n + 1 then hlf - 1 else 0) 66 := by
    rw [pack_pad (fun _ => hlf - 1) (n + 1) 66 (by omega), pack_const]
  have h2 : hlf - 1 < fld := by rw [hlf_eq, fld_eq]; norm_num
  change pack f 66 &&& ((hlf - 1) * one (n + 1)) = _
  rw [h1, pack_land hf (fun k _ => by split_ifs; exacts [h2, fld_pos]),
    ← pack_pad (fun k => f k % hlf) (n + 1) 66 (by omega)]
  refine pack_congr fun k _ => ?_
  split_ifs
  · rw [hlf_eq, Nat.and_two_pow_sub_one_eq_mod]
  · exact Nat.and_zero _

theorem half_shift (g s : ℕ → ℕ) (m : ℕ) (h0 : g 0 < hlf) (hm : g m = 0) :
    pack (fun k => g k + hlf * s k) m >>> 128 = pack (fun k => s k + hlf * g (k + 1)) m := by
  have h : g 0 + hlf * pack (fun k => s k + hlf * g (k + 1)) m =
      pack (fun k => g k + hlf * s k) m + g m * fld ^ m := by
    clear hm
    induction m with
    | zero => simp [pack]
    | succ m ih =>
      have e1 : pack (fun k => s k + hlf * g (k + 1)) (m + 1) =
        pack (fun k => s k + hlf * g (k + 1)) m + (s m + hlf * g (m + 1)) * fld ^ m := by
          rw [pack, sum_range_succ, pack]
      have e2 : pack (fun k => g k + hlf * s k) (m + 1) =
        pack (fun k => g k + hlf * s k) m + (g m + hlf * s m) * fld ^ m := by
          rw [pack, sum_range_succ, pack]
      rw [e1, e2, mul_add, ← add_assoc, ih, pow_succ, fld_hlf]
      ring
  rw [hm, zero_mul, add_zero] at h
  rw [← h, Nat.shiftRight_eq_div_pow, ← hlf_eq, Nat.add_mul_div_left _ _ hlf_pos,
    Nat.div_eq_of_lt h0, zero_add]

/-- Only the contacts before `n` count if the later sums are equal to the first one. -/
theorem ev_cut {P : ℕ → Plane} {N n : ℕ} {g s g' s' : ℕ → ℕ} (hn : n ≤ N)
    (h : ∀ k, n ≤ k → k ≤ N → g k = g 0 ∧ s k = s 0) (h' : ∀ k, k ≤ N → g' k = g k ∧ s' k = s k) :
    ev P N g s = ev P n g' s' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [ev, ev, sum_range_add]
  have h0 : ∑ x ∈ range d, (((g (n + x + 1) : ℝ) - g (n + x)) * (P (n + x)).re +
      (((s (n + x + 1) : ℝ) - s (n + x)) - ((g (n + x + 1) : ℝ) - g (n + x))) * (P (n + x)).im) = 0 := by
    refine sum_eq_zero fun x hx => ?_
    have hx := Finset.mem_range.mp hx
    have a := h (n + x) (by omega) (by omega)
    have b := h (n + x + 1) (by omega) (by omega)
    rw [a.1, a.2, b.1, b.2]; ring
  rw [h0, add_zero]
  refine sum_congr rfl fun c hc => ?_
  have hc := Finset.mem_range.mp hc
  have a := h' c (by omega)
  have b := h' (c + 1) (by omega)
  rw [a.1, a.2, b.1, b.2]

set_option maxHeartbeats 1000000 in
/-- The state behind a long number that passes the first two tests. -/
theorem read_state {P : ℕ → Plane} {D Z n : ℕ} {E : ℝ} (h : State P D Z E) (hn : n < 64)
    (h1 : (Z >>> 256) >>> 16768 < off)
    (h2 : ((Z >>> 256) % fld ^ 65) >>> (256 * n) = ((Z >>> 256) % fld) * one (65 - n)) :
    ∃ g s : ℕ → ℕ, (∀ k, g k < off ∧ s k < off) ∧ g n = g 0 ∧ s n = s 0 ∧ E ≤ D * ev P n g s ∧
      low n (Z >>> 256) = pack g (n + 1) ∧ low n ((Z >>> 256) >>> 128) = pack s (n + 1) := by
  obtain ⟨j, g, s, hZ, hj, hb, hE⟩ := h
  set F : ℕ → ℕ := fun k => g k + hlf * s k with hF
  have hoff : off < hlf := by rw [off_eq, hlf_eq]; norm_num
  -- the last field bounds all others
  have h3 : hlf * s 65 * fld ^ 65 ≤ Z >>> 256 := by
    have a1 : pack F 66 ≤ Z >>> 256 := by
      rw [Nat.shiftRight_eq_div_pow, ← fld_eq, Nat.le_div_iff_mul_le fld_pos, hZ, mul_comm]
      exact Nat.le_add_left _ _
    refine le_trans ?_ ((pack_last F 65).trans a1)
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have h4 : s 65 < off := by
    refine lt_of_le_of_lt ?_ h1
    have a2 : (2 : ℕ) ^ 16768 = hlf * fld ^ 65 := by
      rw [fld_pow, hlf_eq, ← pow_add]
    rw [Nat.shiftRight_eq_div_pow _ 16768, a2,
      Nat.le_div_iff_mul_le (Nat.mul_pos hlf_pos (pow_pos fld_pos _))]
    calc _ = hlf * s 65 * fld ^ 65 := by ring
      _ ≤ _ := h3
  have gl (k : ℕ) (hk : k < 66) : g k < off := lt_of_le_of_lt (hb k hk).1 h4
  have sl (k : ℕ) (hk : k < 66) : s k < off := lt_of_le_of_lt (hb k hk).2 h4
  have Fl (k : ℕ) (hk : k < 66) : F k < fld := by
    calc F k < hlf + hlf * s k := by have := gl k hk; simp only [hF]; omega
      _ = hlf * (s k + 1) := by ring
      _ ≤ hlf * hlf := Nat.mul_le_mul_left _ (by have := sl k hk; omega)
      _ = fld := fld_hlf.symm
  have hjf : j < fld := by
    have a1 : g 65 + hlf * s 65 < hlf * off := by
      calc _ < hlf + hlf * s 65 := by have := gl 65 (by norm_num); omega
        _ = hlf * (s 65 + 1) := by ring
        _ ≤ hlf * off := Nat.mul_le_mul_left _ h4
    calc j ≤ 4096 * (g 65 + hlf * s 65) := hj
      _ ≤ 4096 * (hlf * off) := Nat.mul_le_mul_left _ a1.le
      _ < fld := by rw [hlf_eq, off_eq, fld_eq]; norm_num
  have hZ1 : Z >>> 256 = pack F 66 := by
    rw [Nat.shiftRight_eq_div_pow, ← fld_eq, hZ, Nat.add_mul_div_left _ _ fld_pos,
      Nat.div_eq_of_lt hjf, zero_add]
  rw [hZ1] at h2 ⊢
  -- no force after the last contact
  have h5 (k : ℕ) (hk : k < 65 - n) : F (n + k) = F 0 := by
    rw [pack_mod_pow (m := 65) (fun k hk => Fl k (by omega)), pack_mod (m := 65) (Fl 0 (by norm_num)),
      ← pack_const] at h2
    have e : pack F 65 >>> (256 * n) = pack (fun k => F (n + k)) (65 - n) := by
      have := pack_drop (f := F) (m := 65 - n) n (fun j hj => Fl j (by omega))
      rwa [show n + (65 - n) = 65 by omega] at this
    rw [e] at h2
    exact pack_inj (fun j hj => Fl _ (by omega)) (fun j _ => Fl 0 (by norm_num)) h2 hk
  have Fm (k : ℕ) (hk : k < 66) : F k % hlf = g k ∧ F k / hlf = s k := by
    have := (gl k hk).trans hoff
    exact ⟨lo_mk this, hi_mk this⟩
  have h6 (k : ℕ) (h1 : n ≤ k) (h2 : k < 65) : g k = g 0 ∧ s k = s 0 := by
    have := h5 (k - n) (by omega)
    rw [show n + (k - n) = k by omega] at this
    rw [← (Fm k (by omega)).1, ← (Fm k (by omega)).2, this, (Fm 0 (by norm_num)).1,
      (Fm 0 (by norm_num)).2]
    exact ⟨rfl, rfl⟩
  -- everything is zero outside the fields that are used
  let g' : ℕ → ℕ := fun k => if k < 66 then g k else 0
  let s' : ℕ → ℕ := fun k => if k < 66 then s k else 0
  have g'e (k : ℕ) (hk : k < 66) : g' k = g k := if_pos hk
  have s'e (k : ℕ) (hk : k < 66) : s' k = s k := if_pos hk
  have hF' : pack F 66 = pack (fun k => g' k + hlf * s' k) 66 :=
    pack_congr fun k hk => by simp only [hF]; rw [g'e k hk, s'e k hk]
  have L1 : low n (pack F 66) = pack g' (n + 1) := by
    rw [low_eq hn Fl]
    exact pack_congr fun k hk => by rw [(Fm k (by omega)).1, g'e k (by omega)]
  have g'l (k : ℕ) : g' k < hlf := by
    simp only [g']; split_ifs with hk
    exacts [(gl k hk).trans hoff, hlf_pos]
  have s'l (k : ℕ) (hk : k < 66) : s' k < hlf := by rw [s'e k hk]; exact (sl k hk).trans hoff
  have L2 : low n (pack F 66 >>> 128) = pack s' (n + 1) := by
    have a1 := half_shift g' s' 66 (g'l 0) (if_neg (lt_irrefl _))
    have a2 : ∀ k < 66, s' k + hlf * g' (k + 1) < fld := fun k hk => by
      calc s' k + hlf * g' (k + 1) < hlf + hlf * g' (k + 1) := by have := s'l k hk; omega
        _ = hlf * (g' (k + 1) + 1) := by ring
        _ ≤ hlf * hlf := Nat.mul_le_mul_left _ (g'l _)
        _ = fld := fld_hlf.symm
    rw [hF', a1, low_eq hn a2]
    exact pack_congr fun k hk => lo_mk (s'l k (by omega))
  refine ⟨g', s', fun k => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : 0 < off := by rw [off_eq]; norm_num
    simp only [g', s']
    split_ifs with hk
    exacts [⟨gl k hk, sl k hk⟩, ⟨h0, h0⟩]
  · rw [g'e n (by omega), g'e 0 (by norm_num)]; exact (h6 n le_rfl (by omega)).1
  · rw [s'e n (by omega), s'e 0 (by norm_num)]; exact (h6 n le_rfl (by omega)).2
  · refine hE.trans (le_of_eq ?_)
    rw [ev_cut (N := 64) (by omega) (fun k hk h => h6 k hk (by omega)) (fun k hk => ⟨g'e k (by omega), s'e k (by omega)⟩)]
  · exact L1
  · exact L2

/-! ## Branches -/

def brAt (B : List Br) (k : ℕ) : Br := nth B default k

/-- The sum of the support values of the rotated normals. -/
def sumH (R : Rot) (b : Br) : ℝ := hv W (R.ap b.u) + hv W (R.ap b.v) + hv W (R.ap b.w)

/-- Branch `s.2` is the first balanced set that is too wide at the rotation `s.1`. -/
def SelOK (D : ℕ) (B : List Br) (s : Sel) : Prop :=
  s.1.ok = true ∧ s.2 < B.length ∧ (s.1.r * (brAt B s.2).G : ℝ) ≤ D * sumH W s.1 (brAt B s.2) ∧
  ∀ q < s.2, D * sumH W s.1 (brAt B q) ≤ (s.1.r * (brAt B q).G : ℝ)

/-- For every rotation some balanced set is too wide. -/
def Escapes (D : ℕ) (B : List Br) : Prop :=
  ∀ R : Rot, R.ok = true → ∃ k < B.length,
    (R.r * (brAt B k).G : ℝ) < D * sumH W R (brAt B k)

theorem exists_first {D : ℕ} {B : List Br} (hE : Escapes W D B) (R : Rot) (hR : R.ok = true) :
    ∃ k, SelOK W D B (R, k) := by
  classical
  have h := hE R hR
  refine ⟨Nat.find h, hR, (Nat.find_spec h).1, (Nat.find_spec h).2.le, fun q hq => ?_⟩
  have h1 := Nat.find_min h hq
  have h2 : Nat.find h < B.length := (Nat.find_spec h).1
  change q < Nat.find h at hq
  exact not_lt.mp fun h3 => h1 ⟨hq.trans h2, h3⟩

theorem ok_small {R : Rot} (h : R.ok = true) : R.Small := by
  rw [Rot.ok, Bool.and_eq_true] at h
  exact Nat.blt_eq.mp h.2

def Br.Small (b : Br) : Prop := b.u.Small ∧ b.v.Small ∧ b.w.Small
instance (v : V) : Decidable v.Small := Nat.decLt _ _
instance (b : Br) : Decidable b.Small := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ## The sum of the inequalities -/

section Sum

variable {A D : ℕ} {B : List Br} (hA : ∀ z, Fit (lbl A z)) (hB : ∀ b ∈ B, b.Small)

include hA in
/-- The force of a rotated normal on its contact. -/
theorem fits_value {R : Rot} {v : V} {z : ℕ} (hR : R.Small) (hv' : v.Small)
    (h : par (rotU R v) (lbl A z) = true) : dot (un (rotU R v)) (pt W A z) = hv W (R.ap v) := by
  obtain ⟨e1, e2, _, e4⟩ := un_rotU hR hv'
  obtain ⟨g, g1, g2⟩ := par_spec h (hA z) e4
  rw [pt, mul_value W g g1 g2]
  exact hv_congr W e1 e2

theorem any_value {R : Rot} {v : V} (z : ℕ) (hR : R.Small) (hv' : v.Small) :
    dot (un (rotU R v)) (pt W A z) ≤ hv W (R.ap v) := by
  obtain ⟨e1, e2, _, _⟩ := un_rotU hR hv'
  rw [← hv_congr W e1 e2]
  exact dot_le W _ _

theorem fit_rot {R : Rot} {b : Br} (hR : R.Small) (hb : b.Small) :
    ∀ u ∈ [rotU R b.u, rotU R b.v, rotU R b.w], Fit u := by
  intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl
  exacts [(un_rotU hR hb.1).2.2.1, (un_rotU hR hb.2.1).2.2.1, (un_rotU hR hb.2.2).2.2.1]

theorem guard (w x y z : ℕ) : (x < 64 ∧ y < 64 ∧ z < 64 ∧ w * (gd x * (gd y * gd z)) = w) ∨
    w * (gd x * (gd y * gd z)) = 0 := by
  rcases Nat.lt_or_ge x 64 with hx | hx
  · rcases Nat.lt_or_ge y 64 with hy | hy
    · rcases Nat.lt_or_ge z 64 with hz | hz
      · exact Or.inl ⟨hx, hy, hz, by rw [gd_small hx, gd_small hy, gd_small hz]; ring⟩
      · exact Or.inr (by rw [gd_big hz]; ring)
    · exact Or.inr (by rw [gd_big hy]; ring)
  · exact Or.inr (by rw [gd_big hx]; ring)

include hA hB

theorem addRow_spec {k w x y z Z g m : ℕ} {s : Sel} (hs : SelOK W D B s)
    (h : State (pt W A) D Z (g - m)) {f : ℕ → ℕ → ℕ → Bool}
    (hc : addRow B A k (w * (gd x * (gd y * gd z))) x y z s Z g m f = true) :
    ∃ Z g m : ℕ, State (pt W A) D Z (g - m) ∧ f Z g m = true := by
  obtain ⟨R, n⟩ := s
  obtain ⟨hR, hn, hs1, hs2⟩ := hs
  have hR := ok_small hR
  have mem (q : ℕ) (hq : q < B.length) : (brAt B q).Small := by
    rw [brAt, nth_getElem _ _ _ hq]; exact hB _ (List.getElem_mem hq)
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  cases k with
  | zero =>
    have hb := mem n hn
    change strict A _ x y z R (brAt B n) Z g m f = true at hc
    change (R.r * (brAt B n).G : ℝ) ≤ D * sumH W R (brAt B n) at hs1
    have hfit := fit_rot (b := brAt B n) hR hb
    revert hc hfit hb hs1
    generalize brAt B n = b
    intro hb hc hs1 hfit
    obtain ⟨G, a, b, c⟩ := b
    set w' := w * (gd x * (gd y * gd z)) with hw
    have hc' : (par (rotU R a) (lbl A x) && (par (rotU R b) (lbl A y) && (par (rotU R c) (lbl A z) &&
        f (Z + w' * ((pos (rotU R a) * aft x + ngt (rotU R a) * bef x) + ((pos (rotU R b) * aft y +
          ngt (rotU R b) * bef y) + (pos (rotU R c) * aft z + ngt (rotU R c) * bef z))))
          (g + w' * (R.r * G)) m))) = true := by rw [← and_eq, ← and_eq, ← and_eq]; exact hc
    simp only [Bool.and_eq_true] at hc'
    obtain ⟨p1, p2, p3, hf⟩ := hc'
    refine ⟨_, _, _, ?_, hf⟩
    rcases guard w x y z with ⟨hx, hy, hz, hw'⟩ | hw' <;> rw [← hw] at hw'
    · rw [hw']
      refine (three W A h (p := pos) (q := ngt) (rotU R a) (rotU R b) (rotU R c) x y z w hfit hx hy hz).mono ?_
      rw [dt_un, dt_un, dt_un, fits_value W hA hR hb.1 p1, fits_value W hA hR hb.2.1 p2,
        fits_value W hA hR hb.2.2 p3]
      have := mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg (α := ℝ) w)
      simp only [sumH] at this
      push_cast; linarith
    · rw [hw', zero_mul, zero_mul, add_zero, add_zero]; exact h
  | succ q =>
    have hc' : (Nat.blt q n && weak (w * (gd x * (gd y * gd z))) x y z R (brAt B q) Z g m f) = true := by
      rw [← and_eq]; exact hc
    simp only [Bool.and_eq_true, Nat.blt_eq] at hc'
    obtain ⟨hq, hc⟩ := hc'
    have hb := mem q (hq.trans hn)
    have hs1 := hs2 q hq
    change D * sumH W R (brAt B q) ≤ (R.r * (brAt B q).G : ℝ) at hs1
    have hfit := fit_rot (b := brAt B q) hR hb
    revert hc hfit hb hs1
    generalize brAt B q = b
    intro hc hb hs1 hfit
    obtain ⟨G, a, b, c⟩ := b
    set w' := w * (gd x * (gd y * gd z)) with hw
    have hf : f (Z + w' * ((ngt (rotU R a) * aft x + pos (rotU R a) * bef x) + ((ngt (rotU R b) * aft y +
          pos (rotU R b) * bef y) + (ngt (rotU R c) * aft z + pos (rotU R c) * bef z))))
          g (m + w' * (R.r * G)) = true := hc
    refine ⟨_, _, _, ?_, hf⟩
    rcases guard w x y z with ⟨hx, hy, hz, hw'⟩ | hw' <;> rw [← hw] at hw'
    · rw [hw']
      refine (three W A h (p := ngt) (q := pos) (rotU R a) (rotU R b) (rotU R c) x y z w (fun u hu => by
        have := hfit u hu; rw [Fit] at this; omega) hx hy hz).mono ?_
      rw [dt_swap (pos _) (ngt _), dt_swap (pos _) (ngt _), dt_swap (pos _) (ngt _), dt_un, dt_un, dt_un]
      have v1 := any_value W (A := A) x hR hb.1
      have v2 := any_value W (A := A) y hR hb.2.1
      have v3 := any_value W (A := A) z hR hb.2.2
      have v4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add v1 v2) v3) hD
      have := mul_le_mul_of_nonneg_left (v4.trans hs1) (Nat.cast_nonneg (α := ℝ) w)
      push_cast; linarith
    · rw [hw', zero_mul, zero_mul, add_zero, add_zero]; exact h

theorem rowAll_spec (l : List Row) {p : List Sel} (hp : ∀ s ∈ p, SelOK W D B s) {Z g m : ℕ}
    (h : State (pt W A) D Z (g - m)) {f : ℕ → ℕ → ℕ → Bool} (hc : rowAll B A l p Z g m f = true) :
    ∃ Z g m : ℕ, State (pt W A) D Z (g - m) ∧ f Z g m = true := by
  induction l generalizing p Z g m with
  | nil => exact ⟨Z, g, m, h, hc⟩
  | cons r l ih =>
    obtain ⟨e, k, w, x, y, z⟩ := r
    obtain ⟨s, p', hs, hp', h1⟩ := from'_spec hc
    obtain ⟨Z', g', m', h2, h3⟩ := addRow_spec W hA hB (hp s hs) h h1
    exact ih (fun s hs => hp s (hp' s hs)) h2 h3

end Sum

theorem prior_spec {A n : ℕ} {prior : List (ℕ × ℕ)}
    (hpr : ∀ x ∈ prior, rk W (un x.1) ≤ rk W (un x.2)) {l : List ℕ} (h : priorOK A n prior l = true) :
    ∀ s ∈ l, s % 64 < n ∧ s / 64 % 64 < n ∧
      rk W (un (lbl A (s % 64))) ≤ rk W (un (lbl A (s / 64 % 64))) := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have h' : (Nat.blt (s % 64) n && (Nat.blt (s / 64 % 64) n &&
        (Nat.beq (nth prior (0, 0) (s / 4096)).1 (lbl A (s % 64)) &&
        (Nat.beq (nth prior (0, 0) (s / 4096)).2 (lbl A (s / 64 % 64)) && priorOK A n prior l)))) = true := by
      rw [← and_eq, ← and_eq, ← and_eq, ← and_eq]; exact h
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h'
    obtain ⟨a, b, c, d, e⟩ := h'
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · refine ⟨a, b, ?_⟩
      rw [← c, ← d]
      rcases nth_mem_or prior (0, 0) (t / 4096) with h1 | h1
      · exact hpr _ h1
      · rw [h1]
    · exact ih e t ht

/-! The operations of the checker in the usual notation. These are stated for variables, so that no
kernel has to unfold a shift by a large number. -/

theorem shr_nota (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem add_nota (a b : ℕ) : Nat.add a b = a + b := rfl
theorem sub_nota (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem mul_nota (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem mod_nota (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem pow_nota (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem succ_nota (a : ℕ) : Nat.succ a = a + 1 := rfl

theorem final_eq (D : ℕ) (pr : List ℕ) (r l n ex t Z : ℕ) : final D pr r l n ex t Z =
    (Nat.blt (Z >>> 16768) off &&
      (Nat.beq ((Z % fld ^ 65) >>> (256 * n)) (Z % fld * one (65 - n)) &&
      (Nat.blt 0 t && (Nat.blt (lim D t) (2 ^ 254) &&
      now (top + lim D t) fun K => now (low n Z >>> 256) fun X =>
      now ((low n (Z >>> 128) + off * one (n + 1) - low n Z) >>> 256)
        fun Y => lengthOK pr K r l n ex X Y)))) := by
  simp only [final, and_eq, shr_nota, add_nota, sub_nota, mul_nota, mod_nota, pow_nota, succ_nota]

/-! ## A final case is impossible -/

set_option maxHeartbeats 1000000 in
theorem leaf_sound {D : ℕ} (hD : 0 < D) {B : List Br} (hB : ∀ b ∈ B, b.Small) {p : List Sel}
    {prior : List (ℕ × ℕ)} {l : Leaf} (hp : ∀ s ∈ p, SelOK W D B s)
    (hpr : ∀ x ∈ prior, rk W (un x.1) ≤ rk W (un x.2)) (h : l.check D B p prior = true) : False := by
  obtain ⟨R, L, sup, flo, row, pr, ex⟩ := l
  have h' : (turn okR linkR R && (turn okL linkL L && now (len R) fun r => now (len L) fun l =>
    now (r + l + 3) fun n => now (labels R L) (check1 D B p prior sup flo row pr ex r l n))) = true := by
      rw [← and_eq, ← and_eq]; exact h
  clear h
  simp only [Bool.and_eq_true, now_eq, len_eq] at h'
  obtain ⟨hR, hL, h⟩ := h'
  obtain ⟨hR, lR⟩ := turn_spec sideR hR
  obtain ⟨hL, lL⟩ := turn_spec sideL hL
  set r := R.length with hr
  set l := L.length with hl
  set n := r + l + 3 with hn
  have hA := lbl_fit lR lL
  have hlb := lbl_eq lR lL
  set A := labels R L with hAdef
  have h' : (Nat.blt n 64 && (priorOK A n prior pr && rowAll B A row p
      (supAll A sup + supT (hlf + 1) 1 0 flo) 0 0 fun Z g m =>
        now (Z >>> 256) (final D pr r l n ex (g - m)))) = true := by rw [← and_eq, ← and_eq]; exact h
  clear h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h'
  obtain ⟨hn64, hprior, h⟩ := h'
  have hprior := prior_spec W hpr hprior
  let P : ℕ → Plane := pt W A
  let t : ℕ → ℕ := fun c => rk W (un (lbl A c))
  -- the floor
  have hfl : (P 0).re ≤ (P 1).re := by
    change (W.polygon.vertex (ct W (un (lbl A 0)))).re ≤ (W.polygon.vertex (ct W (un (lbl A 1)))).re
    rw [hlb, hlb, labs_zero, labs_one, un_dn1, un_dn2, ct_minus, ct_plus, W.polygon.base_zero]
    exact W.polygon.tip_re.le
  have S1 : State P D (supT (hlf + 1) 1 0 flo) 0 := by
    have h1 : hlf + 1 < fld := by rw [hlf_eq, fld_eq]; norm_num
    have h2 : pos (hlf + 1) = hlf + 1 ∧ ngt (hlf + 1) = 0 := by
      have := parts (p := hlf + 1) (m := 0) (by simpa using h1)
      simpa using this
    have h3 : (1 : ℕ) < hlf := by rw [hlf_eq]; norm_num
    have l1 : lo (hlf + 1) = 1 := by
      have := lo_mk (b := 1) h3
      rwa [mul_one, add_comm] at this
    have l2 : hi (hlf + 1) = 1 := by
      have := hi_mk (b := 1) h3
      rwa [mul_one, add_comm] at this
    have h4 := ((State.zero (P := P) (D := D)).add (by norm_num : 1 < 64) flo (hlf + 1) 0
      (by rw [l1, l2, lo_zero, hi_zero])).add (by norm_num : 0 < 64) flo 0 (hlf + 1)
      (by rw [l1, l2, lo_zero, hi_zero])
    have e : supT (hlf + 1) 1 0 flo = 0 + flo * ((hlf + 1) * aft 1 + 0 * bef 1) +
        flo * (0 * aft 0 + (hlf + 1) * bef 0) := by
      simp only [supT, Nat.add_eq, Nat.mul_eq]
      rw [h2.1, h2.2, gd_small (by norm_num), gd_small (by norm_num)]; ring
    rw [e]
    refine h4.mono ?_
    rw [dt_swap (hlf + 1) 0]
    have hdt (q : Plane) : dt (hlf + 1) 0 q = q.re := by
      rw [dt, l1, l2, lo_zero, hi_zero]; push_cast; ring
    rw [hdt, hdt]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfl
      (Nat.cast_nonneg (α := ℝ) D)) (Nat.cast_nonneg (α := ℝ) flo)
    linarith
  have S2 : State P D (supAll A sup + supT (hlf + 1) 1 0 flo) ((0 : ℕ) - (0 : ℕ)) :=
    (supAll_spec W A hA sup S1).mono (by simp)
  obtain ⟨Z, g₀, m₀, S3, h⟩ := rowAll_spec W hA hB row hp S2 h
  rw [now_eq] at h
  obtain ⟨T, hT⟩ : ∃ T, T = g₀ - m₀ := ⟨_, rfl⟩
  rw [← hT] at h
  set M := lim D T with hM
  have h' := h
  rw [final_eq] at h'
  clear h
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, now_eq] at h'
  obtain ⟨k1, k2, hTpos, hMlt, h⟩ := h'
  obtain ⟨g, s, hb, g0, s0, hE, l1, l2⟩ := read_state S3 hn64 k1 k2
  rw [l1, l2] at h
  -- the two coordinates of the partial sums
  let y : ℕ → ℕ := fun k => s k + off - g k
  have yr (k : ℕ) : (y k : ℝ) = s k + off - g k := by
    simp only [y]
    rw [Nat.cast_sub (by have := (hb k).1; omega)]; push_cast; ring
  have hoff : off = 2 ^ 112 := off_eq
  have fb (k : ℕ) : g k < 2 ^ 113 := by
    have := (hb k).1; rw [hoff] at this
    exact this.trans (by norm_num)
  have yb (k : ℕ) : y k < 2 ^ 113 := by
    have h1 := (hb k).2
    have h2 : off + off = 2 ^ 113 := by rw [hoff]; norm_num
    simp only [y]; omega
  have hfl2 : 2 ^ 113 ≤ fld := by rw [fld_eq]; norm_num
  have tl (f : ℕ → ℕ) (hf : ∀ k, f k < 2 ^ 113) : pack f (n + 1) >>> 256 = tail f n n := by
    rw [pack_shift ((hf 0).trans_le hfl2), tail]
    exact pack_congr fun k _ => by rw [show n + 1 - n + k = k + 1 by omega]
  have hy : pack s (n + 1) + off * one (n + 1) - pack g (n + 1) = pack y (n + 1) := by
    refine Nat.sub_eq_of_eq_add ?_
    rw [← pack_const, ← pack_add, ← pack_add]
    exact pack_congr fun k _ => by have := (hb k).1; simp only [y]; omega
  rw [hy, tl g fb, tl y yb] at h
  obtain ⟨c1, c2⟩ := lengthOK_spec fb yb hn hMlt h
  clear h k1 k2 l1 l2 hy tl
  let qy : ℕ → ℝ := fun k => (s k : ℝ) - g k
  have dist (lo hi : ℕ) (h : ((g hi : ℝ) - g lo) ^ 2 + ((y hi : ℝ) - y lo) ^ 2 ≤ M) :
      ((g hi : ℝ) - g lo) ^ 2 + (qy hi - qy lo) ^ 2 ≤ (Real.sqrt M) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [yr, yr] at h
    simp only [qy]
    calc _ = _ := by ring
      _ ≤ _ := h
  have hfin := length_bound W (n := n) t P (fun k => (g k : ℝ)) qy
    (fun k _ => by
      change W.polygon.vertex _ = _
      rw [← W.contact_point]; rfl)
    (fun k _ => rk_le W _) ⟨by simp only [g0], by simp only [qy, g0, s0]⟩ (Real.sqrt_nonneg M)
    (fun j => by
      have hvis := visited_interval W hR hL j
      simp only [← hlb] at hvis
      rcases hvis with ⟨lo, hi, a1, a2, a3, a4⟩ | ⟨lo, hi, a1, a2, a3, a4⟩
      · have a4' : ∀ k < n, t k ≤ j ↔ lo ≤ k ∧ k < hi := fun k hk => a4 ⟨k, hk⟩
        refine ⟨lo, hi, a2, a3, Or.inl a4', ?_⟩
        rcases eq_or_lt_of_le a2 with rfl | hlt
        · simp
        rcases c2 lo hi hlt a1 a3 with hs | ⟨q, hx, hq⟩
        · exact dist lo hi hs
        · exfalso
          obtain ⟨hx1, hx2, hx3⟩ := hprior q hx
          change t (q % 64) ≤ t (q / 64 % 64) at hx3
          simp only [Bool.false_eq_true, ite_false] at hq
          rw [← a4' _ hx1, ← a4' _ hx2] at hq
          omega
      · have a4' : ∀ k < n, ¬ t k ≤ j ↔ lo ≤ k ∧ k < hi := fun k hk => by
          rw [not_le]; exact a4 ⟨k, hk⟩
        have a5 : hi ≤ n := by
          clear_value M
          rcases a3 with h | h
          · exact h.trans (by omega)
          · exact h.2
        refine ⟨lo, hi, a2, a5, Or.inr a4', ?_⟩
        rcases eq_or_lt_of_le a2 with rfl | hlt
        · simp
        rcases c1 lo hi hlt a1 a3 with hs | ⟨q, hx, hq⟩
        · exact dist lo hi hs
        · exfalso
          obtain ⟨hx1, hx2, hx3⟩ := hprior q hx
          change t (q % 64) ≤ t (q / 64 % 64) at hx3
          simp only [ite_true] at hq
          rw [← a4' _ hx1, ← a4' _ hx2] at hq
          omega)
  -- the contradiction
  have hdiv : D * D * M ≤ T * T - 1 := by
    rw [hM]; exact Nat.mul_div_le _ _
  clear_value M
  have hev : ev P n g s ≤ Real.sqrt M := by
    refine le_trans (le_of_eq ?_) hfin
    refine sum_congr rfl fun c _ => ?_
    simp only [qy]; ring
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hTr0 : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
  have hle : (T : ℝ) ≤ D * Real.sqrt M := by
    have : (T : ℝ) = g₀ - m₀ := by rw [hT, Nat.cast_sub (by omega)]
    rw [this]
    exact hE.trans (mul_le_mul_of_nonneg_left hev hDr.le)
  have hsq : (T : ℝ) ^ 2 ≤ D ^ 2 * M := by
    have := pow_le_pow_left₀ hTr0.le hle 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at this
  have hnat : T * T ≤ D * D * M := by
    have : ((T * T : ℕ) : ℝ) ≤ ((D * D * M : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
      calc (T : ℝ) * T = (T : ℝ) ^ 2 := (pow_two _).symm
        _ ≤ (D : ℝ) ^ 2 * M := hsq
        _ = D * D * M := by rw [pow_two]
    exact_mod_cast this
  have : 0 < T * T := Nat.mul_pos hTpos hTpos
  omega

/-! ## The case tree -/

/-- The path `p` of rotations and the comparisons `prior` are impossible together. With `some (R, k)`,
the same for the rotation `R` and all its branches from `k` on. -/
def Holds (D : ℕ) (B : List Br) (m : Option Sel) (p : List Sel) (prior : List (ℕ × ℕ)) : Prop :=
  Escapes W D B → (∀ s ∈ p, SelOK W D B s) → (∀ x ∈ prior, rk W (un x.1) ≤ rk W (un x.2)) →
    match m with
    | none => False
    | some s => ∀ j, s.2 ≤ j → ¬ SelOK W D B (s.1, j)

/-- The holes of a tree are proven. -/
def Tree.Holes (D : ℕ) (B : List Br) (t : Tree) : Option Sel → List Sel → List (ℕ × ℕ) → Prop :=
  Tree.rec (motive := fun _ => Option Sel → List Sel → List (ℕ × ℕ) → Prop)
    (fun _ _ _ _ => True)
    (fun _ p q => Holds W D B none p q)
    (fun u v _ _ iha ihb _ p q => iha none p ((u, v) :: q) ∧ ihb none p ((v, u) :: q))
    (fun R _ ih _ p q => ih (some (R, 0)) p q)
    (fun _ _ iha ihr m p q => Option.rec (motive := fun _ => Prop) True
      (fun s => iha none (s :: p) q ∧ ihr (some (s.1, Nat.succ s.2)) p q) m)
    (fun _ _ _ => True) t

section
variable {W} {D : ℕ} {B : List Br} {m : Option Sel} {p : List Sel} {q : List (ℕ × ℕ)}

theorem Holes.leaf (l : Leaf) : (Tree.leaf l).Holes W D B m p q := trivial
theorem Holes.nil : Tree.nil.Holes W D B m p q := trivial
theorem Holes.hole (h : Holds W D B none p q) : Tree.hole.Holes W D B m p q := h
theorem Holes.cmp {u v : ℕ} {a b : Tree} (ha : a.Holes W D B none p ((u, v) :: q))
    (hb : b.Holes W D B none p ((v, u) :: q)) : (Tree.cmp u v a b).Holes W D B m p q := ⟨ha, hb⟩
theorem Holes.rot {R : Rot} {a : Tree} (h : a.Holes W D B (some (R, 0)) p q) :
    (Tree.rot R a).Holes W D B m p q := h
theorem Holes.cons {R : Rot} {k : ℕ} {a r : Tree} (ha : a.Holes W D B none ((R, k) :: p) q)
    (hr : r.Holes W D B (some (R, Nat.succ k)) p q) : (Tree.cons a r).Holes W D B (some (R, k)) p q :=
  ⟨ha, hr⟩

end

theorem check_sound {D : ℕ} (hD : 0 < D) {B : List Br} (hB : ∀ b ∈ B, b.Small) (t : Tree)
    {m : Option Sel} {p : List Sel} {prior : List (ℕ × ℕ)} (hg : t.good = true)
    (h : t.check D B m p prior = true) (hh : t.Holes W D B m p prior) : Holds W D B m p prior := by
  induction t generalizing m p prior with
  | leaf l => cases m with
    | none => exact fun _ hp hq => leaf_sound W hD hB hp hq h
    | some s => exact absurd h (by simp [Tree.check])
  | hole => cases m with
    | none => exact hh
    | some s => exact absurd h (by simp [Tree.check])
  | cmp u v a b iha ihb => cases m with
    | none =>
      have h' : (a.check D B none p ((u, v) :: prior) && b.check D B none p ((v, u) :: prior)) = true := by
        rw [← and_eq]; exact h
      have hg' : (a.good && b.good) = true := by rw [← and_eq]; exact hg
      simp only [Bool.and_eq_true] at h' hg'
      intro hE hp hq
      rcases le_total (rk W (un u)) (rk W (un v)) with h1 | h1
      · exact iha hg'.1 h'.1 hh.1 hE hp (by simpa using ⟨h1, fun a b hab => hq (a, b) hab⟩)
      · exact ihb hg'.2 h'.2 hh.2 hE hp (by simpa using ⟨h1, fun a b hab => hq (a, b) hab⟩)
    | some s => exact absurd h (by simp [Tree.check])
  | rot R kids ih => cases m with
    | none =>
      have hg' : (R.ok && kids.good) = true := by rw [← and_eq]; exact hg
      rw [Bool.and_eq_true] at hg'
      intro hE hp hq
      obtain ⟨k, hk⟩ := exists_first W hE R hg'.1
      exact ih hg'.2 h hh hE hp hq k (Nat.zero_le _) hk
    | some s => exact absurd h (by simp [Tree.check])
  | cons a rest iha ihr => cases m with
    | none => exact absurd h (by simp [Tree.check])
    | some s =>
      obtain ⟨R, k⟩ := s
      have h' : (a.check D B none ((R, k) :: p) prior &&
          rest.check D B (some (R, k + 1)) p prior) = true := by rw [← and_eq]; exact h
      have hg' : (a.good && rest.good) = true := by rw [← and_eq]; exact hg
      simp only [Bool.and_eq_true] at h' hg'
      intro hE hp hq j hj hs
      rcases eq_or_lt_of_le hj with e | hj
      · change k = j at e
        subst e
        refine iha hg'.1 h'.1 hh.1 hE (fun s hs' => ?_) hq
        rcases List.mem_cons.mp hs' with rfl | hs'
        · exact hs
        · exact hp s hs'
      · exact ihr hg'.2 h'.2 hh.2 hE hp hq j hj hs
  | nil => cases m with
    | none => exact absurd h (by simp [Tree.check])
    | some s =>
      intro _ _ _ j hj hs
      have h1 : s.2 = len B := Nat.beq_eq.mp h
      rw [len_eq] at h1
      have := hs.2.1
      change j < B.length at this
      omega

theorem Holds.of_check {D : ℕ} (hD : 0 < D) {B : List Br} (hB : ∀ b ∈ B, b.Small) (t : Tree)
    {p : List Sel} {prior : List (ℕ × ℕ)} (h : t.checkPart D B p prior = true)
    (hh : t.Holes W D B none p prior) : Holds W D B none p prior := by
  have h' : (t.good && t.check D B none p prior) = true := by rw [← and_eq]; exact h
  rw [Bool.and_eq_true] at h'
  exact check_sound W hD hB t h'.1 h'.2 hh

end Witness

end

end MoserWorm.Polygon

end
