module

public import MoserPolygon.Force
import Mathlib.Tactic

/-! # The length test -/

@[expose] public section

open Finset

namespace MoserWorm.Polygon

noncomputable section

/-- A comparison in `pr` excludes the pair of sums `i < j`. -/
def Excl (pr : List ℕ) (co : Bool) (i j : ℕ) : Prop :=
  ∃ s ∈ pr, if co then (i ≤ s % 64 ∧ s % 64 < j) ∧ ¬(i ≤ s / 64 % 64 ∧ s / 64 % 64 < j)
    else (i ≤ s / 64 % 64 ∧ s / 64 % 64 < j) ∧ ¬(i ≤ s % 64 ∧ s % 64 < j)

theorem rng_bit {i c a b k : ℕ} (h : (rng i c a b).testBit (256 * k + 255) = true) :
    (i ≤ a ∧ a < i + 1 + k) ∧ ¬(i ≤ b ∧ b < i + 1 + k) := by
  rw [rng] at h
  cases h1 : Nat.ble i a with
  | false => rw [h1] at h; exact absurd h (by simp)
  | true =>
    rw [h1] at h
    have h2 := Nat.ble_eq.mp h1
    cases h3 : Nat.blt b i with
    | true =>
      rw [h3] at h
      have h4 := band_bit (p := c) (q := a - i) h
      have h5 := Nat.blt_eq.mp h3
      omega
    | false =>
      rw [h3] at h
      have h4 := band_bit (p := b - i) (q := a - i) h
      omega

theorem mark_bit {pr : List ℕ} {co : Bool} {i c q k : ℕ} (hi : 1 ≤ i)
    (h : (mark co i c (nth pr 0 q)).testBit (256 * k + 255) = true) : Excl pr co i (i + 1 + k) := by
  rcases nth_mem_or pr 0 q with hs | hs
  · refine ⟨_, hs, ?_⟩
    cases co with
    | true => exact rng_bit (a := nth pr 0 q % 64) (b := nth pr 0 q / 64 % 64) h
    | false => exact rng_bit (a := nth pr 0 q / 64 % 64) (b := nth pr 0 q % 64) h
  · exfalso
    rw [hs] at h
    have : (rng i c 0 0).testBit (256 * k + 255) = true := by cases co <;> exact h
    have := (rng_bit this).1
    omega

theorem marks_bit {pr : List ℕ} {co : Bool} {i c F k : ℕ} (hi : 1 ≤ i) (x : ℕ)
    (h : (marks pr co i c x F).testBit (256 * k + 255) = true) :
    F.testBit (256 * k + 255) = true ∨ Excl pr co i (i + 1 + k) := by
  have key (m : ℕ) : ∀ x, (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => F)
      (fun _ ih x => Nat.lor (mark co i c (nth pr 0 (Nat.mod x 16))) (ih (Nat.div x 16))) m x : ℕ).testBit
        (256 * k + 255) = true → F.testBit (256 * k + 255) = true ∨ Excl pr co i (i + 1 + k) := by
    induction m with
    | zero => exact fun _ h => Or.inl h
    | succ m ih =>
      intro x h
      have h' : ((mark co i c (nth pr 0 (x % 16))) ||| (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => F)
        (fun _ ih x => Nat.lor (mark co i c (nth pr 0 (Nat.mod x 16))) (ih (Nat.div x 16))) m
          (x / 16) : ℕ)).testBit (256 * k + 255) = true := h
      rw [Nat.testBit_or, Bool.or_eq_true] at h'
      rcases h' with h' | h'
      · exact Or.inr (mark_bit hi h')
      · exact ih _ h'
  exact key _ _ h

/-! ## Distances of partial sums -/

section Distances

variable (f g : ℕ → ℕ)

/-- the squared norm of a sum -/
def nn (k : ℕ) : ℕ := f k * f k + g k * g k

/-- The last `c` of the sums `0, …, n`. -/
def tail (h : ℕ → ℕ) (n c : ℕ) : ℕ := pack (fun k => h (n + 1 - c + k)) c

/-- The two sums are near or excluded. -/
def Near (pr : List ℕ) (co : Bool) (M i j : ℕ) : Prop :=
  ((f j : ℝ) - f i) ^ 2 + ((g j : ℝ) - g i) ^ 2 ≤ M ∨ Excl pr co i j

variable {f g} (hf : ∀ k, f k < 2 ^ 113) (hg : ∀ k, g k < 2 ^ 113)
include hf hg

theorem nn_lt (k : ℕ) : nn f g k < 2 ^ 227 := by
  have h1 := Nat.mul_lt_mul'' (hf k) (hf k)
  have h2 := Nat.mul_lt_mul'' (hg k) (hg k)
  rw [← pow_add] at h1 h2
  simp only [nn]
  calc _ < 2 ^ (113 + 113) + 2 ^ (113 + 113) := by omega
    _ = 2 ^ 227 := by norm_num

theorem inner_lt (a k : ℕ) : f a * f k + g a * g k < 2 ^ 227 := by
  have h1 := Nat.mul_lt_mul'' (hf a) (hf k)
  have h2 := Nat.mul_lt_mul'' (hg a) (hg k)
  rw [← pow_add] at h1 h2
  calc _ < 2 ^ (113 + 113) + 2 ^ (113 + 113) := by omega
    _ = 2 ^ 227 := by norm_num

/-- The long number of one test. -/
theorem test_number (M a s c : ℕ) :
    ((top + M) * one c + 2 * (f a * pack (fun k => f (s + k)) c + g a * pack (fun k => g (s + k)) c)) -
      (pack (fun k => nn f g (s + k)) c + nn f g a * one c) =
    pack (fun k => top + M + 2 * (f a * f (s + k) + g a * g (s + k)) - (nn f g (s + k) + nn f g a)) c := by
  have hb := nn_lt hf hg
  have ht : 2 ^ 228 ≤ top := by rw [top_eq]; norm_num
  refine Nat.sub_eq_of_eq_add ?_
  rw [← pack_const, ← pack_const, ← pack_mul, ← pack_mul, ← pack_add, ← pack_mul, ← pack_add,
    ← pack_add, ← pack_add]
  exact pack_congr fun k _ => by
    have := hb (s + k)
    have := hb a
    omega

theorem near_spec {pr : List ℕ} {co : Bool} {n M c m ex : ℕ} (hM : M < 2 ^ 254) (hc : c < n)
    (hm : m ≤ c) (h : near pr co n (top + M) c m ex (f (n - c)) (g (n - c)) (nn f g (n - c))
      (tail f n c) (tail g n c) (tail (nn f g) n c) = true) :
    ∀ b < m, Near f g pr co M (n - c) (n - c + 1 + b) := by
  intro b hb
  have h1 := has_bit h hb
  rcases marks_bit (i := n - c) (by omega) ex h1 with h2 | h2
  swap
  · exact Or.inr h2
  refine Or.inl ?_
  have e : n + 1 - c = n - c + 1 := by omega
  have h3 : (((top + M) * one c + 2 * (f (n - c) * pack (fun k => f (n - c + 1 + k)) c +
      g (n - c) * pack (fun k => g (n - c + 1 + k)) c)) -
      (pack (fun k => nn f g (n - c + 1 + k)) c + nn f g (n - c) * one c)).testBit (256 * b + 255) = true := by
    rw [← e]; exact h2
  have hn := nn_lt hf hg
  have hi := inner_lt hf hg (n - c)
  have ht : top + 2 ^ 254 + 2 ^ 228 ≤ fld := by rw [top_eq, fld_eq]; norm_num
  have ht' : 2 ^ 228 ≤ top := by rw [top_eq]; norm_num
  rw [test_number hf hg, pack_testBit (fun j _ => ?_) (by omega) (by norm_num)] at h3
  · have h4 := top_le_of_bit h3
    set a := n - c
    set j := a + 1 + b
    have h5 : nn f g j + nn f g a ≤ M + 2 * (f a * f j + g a * g j) := by
      have := hn j
      have := hn a
      omega
    have h6 : (nn f g j : ℝ) + nn f g a ≤ M + 2 * (f a * f j + g a * g j) := by exact_mod_cast h5
    simp only [nn] at h6
    push_cast at h6
    nlinarith
  · have h5 := hi (n - c + 1 + j)
    omega

/-- A test of the last `c` sums that gives `Φ` and passes on their norms. -/
def Tests (n : ℕ) (G : ℕ → ℕ → (ℕ → Bool) → Bool) (c : ℕ) (Φ : Prop) : Prop :=
  ∀ F, G (tail f n c) (tail g n c) F = true → Φ ∧ F (tail (nn f g) n c) = true

omit hf hg in
theorem tail_cons (h : ℕ → ℕ) {n c : ℕ} (hc : c ≤ n) :
    tail h n (c + 1) = h (n - c) + fld * tail h n c := by
  rw [tail, pack_succ', add_zero, tail]
  have e1 : n + 1 - (c + 1) = n - c := by omega
  rw [e1]
  congr 2
  exact pack_congr fun k _ => by congr 1; omega

omit hf hg in
theorem tail_mod {h : ℕ → ℕ} (hh : ∀ k, h k < fld) {n c : ℕ} (hc : c ≤ n) :
    tail h n (c + 1) % fld = h (n - c) := by
  rw [tail_cons h hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hh _)]
omit hf hg in
theorem tail_shift {h : ℕ → ℕ} (hh : ∀ k, h k < fld) {n c : ℕ} (hc : c ≤ n) :
    tail h n (c + 1) >>> 256 = tail h n c := by
  rw [Nat.shiftRight_eq_div_pow, ← fld_eq, tail_cons h hc, Nat.add_mul_div_left _ _ fld_pos,
    Nat.div_eq_of_lt (hh _), zero_add]

theorem rowT_spec {pr : List ℕ} {co : Bool} {n M ex c m : ℕ} {ih : ℕ → ℕ → (ℕ → Bool) → Bool}
    {Φ : Prop} (hM : M < 2 ^ 254) (hc : c < n) (hm : m ≤ c) (hi : Tests (f := f) (g := g) n ih c Φ)
    {F : ℕ → Bool} (h : rowT pr co n (top + M) ex c m ih (f (n - c)) (g (n - c)) F
      (tail f n c) (tail g n c) = true) :
    (Φ ∧ ∀ b < m, Near f g pr co M (n - c) (n - c + 1 + b)) ∧ F (tail (nn f g) n (c + 1)) = true := by
  obtain ⟨h1, h2⟩ := hi _ h
  have h3 : (near pr co n (top + M) c m (ex >>> (32 * c) % 2 ^ 32) (f (n - c)) (g (n - c))
      (nn f g (n - c)) (tail f n c) (tail g n c) (tail (nn f g) n c) &&
      F (nn f g (n - c) + (tail (nn f g) n c) <<< 256)) = true := by rw [← and_eq]; exact h2
  rw [Bool.and_eq_true] at h3
  refine ⟨⟨h1, near_spec hf hg hM hc hm h3.1⟩, ?_⟩
  rw [tail_cons _ hc.le, mul_comm, fld_eq, ← Nat.shiftLeft_eq]
  exact h3.2

theorem rows_spec {pr : List ℕ} {co : Bool} {n M ex d : ℕ} {G : ℕ → ℕ → (ℕ → Bool) → Bool}
    {Φ : Prop} (hM : M < 2 ^ 254) (hG : Tests (f := f) (g := g) n G d Φ) (k : ℕ) (hk : k + d ≤ n) :
    Tests (f := f) (g := g) n (rows pr co n (top + M) ex d G k) (k + d)
      (Φ ∧ ∀ j < k, ∀ b < j, Near f g pr co M (n - (j + d)) (n - (j + d) + 1 + b)) := by
  have hfl : 2 ^ 113 ≤ fld := by rw [fld_eq]; norm_num
  have ff (k : ℕ) : f k < fld := (hf k).trans_le hfl
  have gg (k : ℕ) : g k < fld := (hg k).trans_le hfl
  induction k with
  | zero =>
    rw [zero_add]
    exact fun F h => ⟨⟨(hG F h).1, by simp⟩, (hG F h).2⟩
  | succ k ih =>
    intro F h
    have e : k + 1 + d = (k + d) + 1 := by omega
    rw [e] at h ⊢
    have h' : now ((tail f n (k + d + 1)) >>> 256) (fun X' => now ((tail g n (k + d + 1)) >>> 256) fun Y' =>
      rowT pr co n (top + M) ex (k + d) k (rows pr co n (top + M) ex d G k)
        ((tail f n (k + d + 1)) % fld) ((tail g n (k + d + 1)) % fld) F X' Y') = true := h
    have hkd : k + d ≤ n := by omega
    rw [now_eq, now_eq, tail_shift ff hkd, tail_shift gg hkd, tail_mod ff hkd, tail_mod gg hkd] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := rowT_spec hf hg hM (by omega) (by omega) (ih hkd) h'
    refine ⟨⟨h1, fun j hj b hb => ?_⟩, h4⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact h2 j hj b hb
    · exact h3 b hb

theorem lengthOK_spec {r l n ex M : ℕ} {pr : List ℕ} (hn : n = r + l + 3) (hM : M < 2 ^ 254)
    (h : lengthOK pr (top + M) r l n ex (tail f n n) (tail g n n) = true) :
    (∀ i j, i < j → 1 ≤ i → (j ≤ r + 2 ∨ i = 1 ∧ j ≤ n) → Near f g pr true M i j) ∧
    (∀ i j, i < j → r + 3 ≤ i → j ≤ n → Near f g pr false M i j) := by
  have hfl : 2 ^ 113 ≤ fld := by rw [fld_eq]; norm_num
  have ff (k : ℕ) : f k < fld := (hf k).trans_le hfl
  have gg (k : ℕ) : g k < fld := (hg k).trans_le hfl
  have t0 : Tests (f := f) (g := g) n (fun _ _ F => F 0) 0 True := fun F h => ⟨trivial, by
    have : tail (nn f g) n 0 = 0 := by simp [tail, pack]
    rw [this]; exact h⟩
  have t1 := rows_spec (pr := pr) (co := false) (ex := ex) hf hg hM t0 (l + 1) (by omega)
  have t2 := rows_spec (pr := pr) (co := true) (ex := ex) hf hg hM t1 (r + 1) (by omega)
  have e1 : n = (n - 1) + 1 := by omega
  have e2 : r + 1 + (l + 1 + 0) = n - 1 := by omega
  rw [e2] at t2
  have h' : now ((tail f n n) >>> 256) (fun X' => now ((tail g n n) >>> 256) fun Y' =>
    rowT pr true n (top + M) ex (n - 1) (n - 1)
      (rows pr true n (top + M) ex (l + 1) (rows pr false n (top + M) ex 0 (fun _ _ F => F 0) (l + 1)) (r + 1))
      ((tail f n n) % fld) ((tail g n n) % fld) (fun _ => true) X' Y') = true := h
  have s1 : tail f n n >>> 256 = tail f n (n - 1) := by
    conv_lhs => rw [show tail f n n = tail f n (n - 1 + 1) by rw [← e1]]
    exact tail_shift ff (by omega)
  have s2 : tail g n n >>> 256 = tail g n (n - 1) := by
    conv_lhs => rw [show tail g n n = tail g n (n - 1 + 1) by rw [← e1]]
    exact tail_shift gg (by omega)
  have s3 : tail f n n % fld = f (n - (n - 1)) := by
    conv_lhs => rw [show tail f n n = tail f n (n - 1 + 1) by rw [← e1]]
    exact tail_mod ff (by omega)
  have s4 : tail g n n % fld = g (n - (n - 1)) := by
    conv_lhs => rw [show tail g n n = tail g n (n - 1 + 1) by rw [← e1]]
    exact tail_mod gg (by omega)
  rw [now_eq, now_eq, s1, s2, s3, s4] at h'
  obtain ⟨⟨⟨⟨-, h3⟩, h2⟩, h1⟩, -⟩ := rowT_spec hf hg hM (by omega) le_rfl t2 h'
  refine ⟨fun i j hij hi hc => ?_, fun i j hij hi hj => ?_⟩
  · by_cases hi1 : i = 1
    · have := h1 (j - 2) (by omega)
      have e3 : n - (n - 1) = i := by omega
      have e4 : n - (n - 1) + 1 + (j - 2) = j := by omega
      rwa [e4, e3] at this
    · have := h2 (r + 2 - i) (by omega) (j - i - 1) (by omega)
      have e3 : n - (r + 2 - i + (l + 1)) = i := by omega
      have e4 : i + 1 + (j - i - 1) = j := by omega
      rwa [e3, e4] at this
  · have := h3 (n - i) (by omega) (j - i - 1) (by omega)
    have e3 : n - (n - i + 0) = i := by omega
    have e4 : i + 1 + (j - i - 1) = j := by omega
    rwa [e3, e4] at this

end Distances

end

end MoserWorm.Polygon

end
