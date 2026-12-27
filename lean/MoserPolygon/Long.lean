module

public import MoserPolygon.Lists
import Mathlib.Tactic
-- Modified by Michael King, 2026: ite_eq_left/ite_eq_right renamed to if_pos/if_neg for Lean 4.33.1. See NOTICE.

/-! # Long numbers -/

@[expose] public section

open Finset

namespace MoserWorm.Polygon

noncomputable section

/-- The long number with the fields `f 0, …, f (m - 1)`. -/
def pack (f : ℕ → ℕ) (m : ℕ) : ℕ := ∑ k ∈ range m, f k * fld ^ k

theorem fld_pow (k : ℕ) : fld ^ k = 2 ^ (256 * k) := by rw [fld_eq, ← pow_mul]

theorem one_eq (k : ℕ) : one k = ∑ i ∈ range k, fld ^ i := by
  rw [Nat.geomSum_eq (by rw [fld_eq]; norm_num) k, one_def]

theorem pack_succ' (f : ℕ → ℕ) (m : ℕ) :
    pack f (m + 1) = f 0 + fld * pack (fun k => f (k + 1)) m := by
  rw [pack, sum_range_succ', pack, mul_sum, add_comm]
  congr 1
  · simp
  · refine sum_congr rfl fun k _ => ?_
    rw [pow_succ]; ring

theorem pack_lt {f : ℕ → ℕ} {m : ℕ} (hf : ∀ k < m, f k < fld) : pack f m < fld ^ m := by
  induction m generalizing f with
  | zero => simp [pack]
  | succ m ih =>
    have h1 := ih (f := fun k => f (k + 1)) (fun k hk => hf (k + 1) (by omega))
    have h0 := hf 0 (by omega)
    rw [pack_succ', pow_succ]
    have : fld * (pack (fun k => f (k + 1)) m + 1) ≤ fld * fld ^ m := Nat.mul_le_mul_left _ h1
    calc _ < fld * (pack (fun k => f (k + 1)) m + 1) := by rw [mul_add]; omega
      _ ≤ _ := by rw [mul_comm (fld ^ m)]; exact this

theorem pack_mod {f : ℕ → ℕ} {m : ℕ} (hf : f 0 < fld) : pack f (m + 1) % fld = f 0 := by
  rw [pack_succ', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf]

theorem pack_shift {f : ℕ → ℕ} {m : ℕ} (hf : f 0 < fld) :
    pack f (m + 1) >>> 256 = pack (fun k => f (k + 1)) m := by
  rw [Nat.shiftRight_eq_div_pow, ← fld_eq, pack_succ', Nat.add_mul_div_left _ _ fld_pos,
    Nat.div_eq_of_lt hf, zero_add]

theorem pack_congr {f g : ℕ → ℕ} {m : ℕ} (h : ∀ k < m, f k = g k) : pack f m = pack g m :=
  sum_congr rfl fun k hk => by rw [h k (Finset.mem_range.mp hk)]

theorem pack_drop {f : ℕ → ℕ} {m : ℕ} (i : ℕ) (hf : ∀ j < i + m, f j < fld) :
    pack f (i + m) >>> (256 * i) = pack (fun k => f (i + k)) m := by
  induction i generalizing f with
  | zero => rw [Nat.mul_zero, Nat.shiftRight_zero, zero_add]; exact pack_congr fun k _ => by rw [zero_add]
  | succ i ih =>
    rw [show 256 * (i + 1) = 256 + 256 * i by ring, Nat.shiftRight_add,
      show i + 1 + m = (i + m) + 1 by ring, pack_shift (hf 0 (by omega)),
      ih (f := fun k => f (k + 1)) (fun j hj => hf (j + 1) (by omega))]
    exact pack_congr fun k _ => by rw [show i + k + 1 = i + 1 + k by ring]

theorem pack_field {f : ℕ → ℕ} {m k : ℕ} (hf : ∀ j < m, f j < fld) (hk : k < m) :
    (pack f m >>> (256 * k)) % fld = f k := by
  obtain ⟨c, rfl⟩ : ∃ c, m = k + (c + 1) := ⟨m - k - 1, by omega⟩
  rw [pack_drop k hf, pack_mod (f := fun j => f (k + j)) (hf _ (by omega)), add_zero]

theorem pack_inj {f g : ℕ → ℕ} {m : ℕ} (hf : ∀ j < m, f j < fld) (hg : ∀ j < m, g j < fld)
    (h : pack f m = pack g m) {k : ℕ} (hk : k < m) : f k = g k := by
  rw [← pack_field hf hk, h, pack_field hg hk]

theorem pack_testBit {f : ℕ → ℕ} {m k b : ℕ} (hf : ∀ j < m, f j < fld) (hk : k < m) (hb : b < 256) :
    (pack f m).testBit (256 * k + b) = (f k).testBit b := by
  rw [← pack_field hf hk, fld_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [hb]

theorem pack_add (f g : ℕ → ℕ) (m : ℕ) : pack (fun k => f k + g k) m = pack f m + pack g m := by
  simp only [pack, add_mul, sum_add_distrib]
theorem pack_mul (c : ℕ) (f : ℕ → ℕ) (m : ℕ) : pack (fun k => c * f k) m = c * pack f m := by
  simp only [pack, mul_sum, mul_assoc]
theorem pack_const (c m : ℕ) : pack (fun _ => c) m = c * one m := by
  rw [one_eq, pack, mul_sum]
theorem pack_one (m : ℕ) : pack (fun _ => 1) m = one m := by rw [pack_const, one_mul]

theorem pack_mod_pow {f : ℕ → ℕ} {m : ℕ} (hf : ∀ k < m, f k < fld) :
    pack f (m + 1) % fld ^ m = pack f m := by
  have : pack f (m + 1) = pack f m + f m * fld ^ m := by rw [pack, sum_range_succ, pack]
  rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (pack_lt hf)]

theorem pack_last (f : ℕ → ℕ) (m : ℕ) : f m * fld ^ m ≤ pack f (m + 1) := by
  have : pack f (m + 1) = pack f m + f m * fld ^ m := by rw [pack, sum_range_succ, pack]
  omega

/-- Fields that are zero from `m` on. -/
theorem pack_pad (f : ℕ → ℕ) (m n : ℕ) (h : m ≤ n) :
    pack (fun k => if k < m then f k else 0) n = pack f m := by
  rw [pack, pack, ← sum_subset (range_mono h)]
  · exact sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_range.mp hk)]
  · intro k _ hk
    rw [if_neg (fun h => hk (Finset.mem_range.mpr h)), zero_mul]

theorem pack_land {f g : ℕ → ℕ} {m : ℕ} (hf : ∀ k < m, f k < fld) (hg : ∀ k < m, g k < fld) :
    pack f m &&& pack g m = pack (fun k => f k &&& g k) m := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and]
  have hi : i = 256 * (i / 256) + i % 256 := (Nat.div_add_mod i 256).symm
  have hb : i % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hfg : ∀ k < m, f k &&& g k < fld := fun k hk => lt_of_le_of_lt Nat.and_le_left (hf k hk)
  by_cases hk : i / 256 < m
  · rw [hi, pack_testBit hf hk hb, pack_testBit hg hk hb, pack_testBit hfg hk hb, Nat.testBit_and]
  · have big {h : ℕ → ℕ} (hh : ∀ k < m, h k < fld) : (pack h m).testBit i = false := by
      refine Nat.testBit_lt_two_pow (lt_of_lt_of_le (pack_lt hh) ?_)
      rw [fld_pow]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [big hf, big hfg]; rfl

/-! ## The constants of the checker -/

/-- `1` after sum `z` -/
def aftF (z k : ℕ) : ℕ := if z < k then 1 else 0
/-- `1` up to sum `z`, and in field `65` -/
def befF (z k : ℕ) : ℕ := if k ≤ z ∨ k = 65 then 1 else 0

theorem pack_aft (z : ℕ) (hz : z < 64) : pack (aftF z) 66 = fld ^ (z + 1) * one (65 - z) := by
  have h : pack (aftF z) 66 = ∑ k ∈ Ico (z + 1) 66, fld ^ k := by
    rw [pack, range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (z + 1)) (by omega : z + 1 ≤ 66)]
    have h0 : ∑ k ∈ Ico 0 (z + 1), aftF z k * fld ^ k = 0 := sum_eq_zero fun k hk => by
      rw [aftF, if_neg (by have := mem_Ico.mp hk; omega), zero_mul]
    rw [h0, zero_add]
    refine sum_congr rfl fun k hk => ?_
    rw [aftF, if_pos (by have := mem_Ico.mp hk; omega), one_mul]
  have e : 66 - (z + 1) = 65 - z := by omega
  rw [h, sum_Ico_eq_sum_range, e, one_eq, mul_sum]
  exact sum_congr rfl fun k _ => pow_add _ _ _

theorem shl (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b

theorem add_shift (a b c : ℕ) :
    Nat.add a (Nat.shiftLeft b (Nat.mul 256 c)) = a + b * fld ^ c := by
  rw [fld_pow, ← shl]; rfl

theorem aft_eq (z : ℕ) (hz : z < 64) : aft z = (z + 1) + fld * pack (aftF z) 66 := by
  have h : aft z = Nat.succ z + one (Nat.sub 65 z) * fld ^ (Nat.add z 2) := add_shift _ _ _
  have e1 : Nat.succ z = z + 1 := rfl
  have e2 : Nat.sub 65 z = 65 - z := rfl
  have e3 : Nat.add z 2 = (z + 1) + 1 := rfl
  rw [h, pack_aft z hz, e1, e2, e3, pow_succ fld (z + 1)]
  generalize one (65 - z) = a
  generalize fld ^ (z + 1) = b
  ring

theorem bef_eq (z : ℕ) (hz : z < 64) : bef z = 64 * (z + 1) + fld * pack (befF z) 66 := by
  have h1 : bef z = 64 * (z + 1) + (one (z + 1) + fld ^ 65) <<< 256 := rfl
  have h2 : pack (befF z) 66 = one (z + 1) + fld ^ 65 := by
    have h3 : pack (befF z) 66 = pack (befF z) 65 + befF z 65 * fld ^ 65 := by
      rw [pack, sum_range_succ, pack]
    have h4 : pack (befF z) 65 = pack (fun k => if k < z + 1 then 1 else 0) 65 :=
      pack_congr fun k hk => by
        simp only [befF]
        by_cases h : k ≤ z
        · rw [if_pos (Or.inl h), if_pos (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]
    rw [h3, h4, pack_pad (fun _ => 1) (z + 1) 65 (by omega), pack_one]
    simp [befF]
  rw [h1, h2, Nat.shiftLeft_eq, ← fld_eq, mul_comm fld]

theorem top_bit : Nat.testBit top 255 = true := by
  rw [top_eq]; exact Nat.testBit_two_pow_self
theorem top_lt : top < fld := by rw [fld_eq, top_eq]; norm_num
theorem top_le_of_bit {x : ℕ} (h : x.testBit 255 = true) : top ≤ x := by
  by_contra hlt
  have : x < 2 ^ 255 := top_eq ▸ not_le.mp hlt
  rw [Nat.testBit_lt_two_pow this] at h
  exact absurd h (by simp)

/-- `top` in the fields `q, …, p - 1` -/
theorem band_bit {p q k : ℕ} (h : (top * (one p - one q)).testBit (256 * k + 255) = true) :
    q ≤ k ∧ k < p := by
  rcases le_total p q with hpq | hpq
  · have : one p - one q = 0 := by
      rw [one_eq, one_eq, Nat.sub_eq_zero_of_le]
      exact sum_le_sum_of_subset (range_mono hpq)
    rw [this, mul_zero, Nat.zero_testBit] at h
    exact absurd h (by simp)
  · have h1 : top * (one p - one q) = pack (fun k => if q ≤ k then top else 0) p := by
      rw [one_eq, one_eq, ← sum_range_add_sum_Ico _ hpq, Nat.add_sub_cancel_left, mul_sum, pack,
        range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le q) hpq]
      have h0 : ∑ k ∈ Ico 0 q, (if q ≤ k then top else 0) * fld ^ k = 0 := sum_eq_zero fun k hk => by
        rw [if_neg (by have := mem_Ico.mp hk; omega), zero_mul]
      rw [h0, zero_add]
      refine sum_congr rfl fun k hk => ?_
      rw [if_pos (mem_Ico.mp hk).1]
    have hlt : ∀ j < p, (if q ≤ j then top else 0) < fld := fun j _ => by
      split_ifs; exacts [top_lt, fld_pos]
    rw [h1] at h
    by_cases hk : k < p
    · refine ⟨?_, hk⟩
      rw [pack_testBit hlt hk (by norm_num)] at h
      by_contra hq
      rw [if_neg hq, Nat.zero_testBit] at h
      exact absurd h (by simp)
    · exfalso
      have : pack (fun k => if q ≤ k then top else 0) p < 2 ^ (256 * k + 255) := by
        refine lt_of_lt_of_le (pack_lt hlt) ?_
        rw [fld_pow]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow this] at h
      exact absurd h (by simp)

theorem has_bit {F m : ℕ} (h : has F (top * one m) = true) {k : ℕ} (hk : k < m) :
    F.testBit (256 * k + 255) = true := by
  have h1 : F &&& (top * one m) = top * one m := Nat.beq_eq.mp h
  have h2 : (top * one m).testBit (256 * k + 255) = true := by
    rw [← pack_const, pack_testBit (fun _ _ => top_lt) hk (by norm_num)]; exact top_bit
  rw [← h1, Nat.testBit_and, Bool.and_eq_true] at h2
  exact h2.1

end

end MoserWorm.Polygon

end
