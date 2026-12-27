module

public import MoserPolygon.Checker
public import MoserWormCover.FiniteArcReduction
public import MoserWormCover.PlanarGeometry
import Mathlib.Tactic

/-! # Vectors and labels of the checker -/

@[expose] public section

open Finset MoserWorm MoserWorm.UpperBound

namespace MoserWorm.Polygon

set_option exponentiation.threshold 1100

noncomputable section

/-! ## Vectors -/

def V.zero : V := ⟨0, 0, 0, 0⟩
def V.x (v : V) : ℝ := (v.a : ℝ) - v.b
def V.y (v : V) : ℝ := (v.c : ℝ) - v.d
def V.pl (v : V) : Plane := ⟨v.x, v.y⟩

/-- positive and negative part of the cross product -/
def crP (u v : V) : ℕ := (u.a * v.c + u.b * v.d) + (u.c * v.b + u.d * v.a)
def crN (u v : V) : ℕ := (u.a * v.d + u.b * v.c) + (u.c * v.a + u.d * v.b)

def dot (v : V) (p : Plane) : ℝ := v.x * p.re + v.y * p.im
def crR (u v : V) : ℝ := u.x * v.y - u.y * v.x

theorem inner_pl (v : V) (p : Plane) : inner ℝ v.pl p = dot v p := by
  rw [inner_plane]; rfl

theorem crP_sub (u v : V) : (crP u v : ℝ) - crN u v = crR u v := by
  simp only [crP, crN, crR, V.x, V.y]; push_cast; ring

theorem dtP_sub (u v : V) : (dtP u v : ℝ) - dtN u v = u.x * v.x + u.y * v.y := by
  simp only [dtP, dtN, V.x, V.y, Nat.add_eq, Nat.mul_eq]; push_cast; ring

/-- The rotated vector, multiplied by `r`. -/
def Rot.ap (R : Rot) (v : V) : V :=
  ⟨(R.m.a * v.a + R.m.b * v.b) + (R.m.c * v.d + R.m.d * v.c),
    (R.m.a * v.b + R.m.b * v.a) + (R.m.c * v.c + R.m.d * v.d),
    (R.m.c * v.a + R.m.d * v.b) + (R.m.a * v.c + R.m.b * v.d),
    (R.m.c * v.b + R.m.d * v.a) + (R.m.a * v.d + R.m.b * v.c)⟩

theorem Rot.ap_x (R : Rot) (v : V) : (R.ap v).x = R.m.x * v.x - R.m.y * v.y := by
  simp only [Rot.ap, V.x, V.y]; push_cast; ring
theorem Rot.ap_y (R : Rot) (v : V) : (R.ap v).y = R.m.y * v.x + R.m.x * v.y := by
  simp only [Rot.ap, V.x, V.y]; push_cast; ring

theorem and_eq (x y : Bool) : Bool.rec (motive := fun _ => Bool) false y x = (x && y) := by
  cases x <;> rfl
theorem now_eq (x : ℕ) (f : ℕ → Bool) : now x f = f x := by cases x <;> rfl

/-! ## Lists -/

theorem nth_getElem {α : Type} (l : List α) (z : α) (i : ℕ) (h : i < l.length) :
    nth l z i = l[i] := by
  induction l generalizing i with
  | nil => simp at h
  | cons x xs ih => cases i with
    | zero => rfl
    | succ j => exact ih j (by simpa using h)

theorem nth_mem_or {α : Type} (l : List α) (z : α) (i : ℕ) : nth l z i ∈ l ∨ nth l z i = z := by
  induction l generalizing i with
  | nil => exact Or.inr rfl
  | cons x xs ih => cases i with
    | zero => exact Or.inl (by simp [nth])
    | succ j =>
      rcases ih j with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h

theorem from'_spec {α : Type} {l : List α} {i : ℕ} {f : α → List α → Bool} (h : from' l i f = true) :
    ∃ x l', x ∈ l ∧ (∀ y ∈ l', y ∈ l) ∧ f x l' = true := by
  induction l generalizing i with
  | nil => exact absurd h (by simp [from'])
  | cons x xs ih => cases i with
    | zero => exact ⟨x, x :: xs, by simp, fun y hy => hy, h⟩
    | succ j =>
      obtain ⟨y, l', hy, hl, hf⟩ := ih (i := j) h
      exact ⟨y, l', by simp [hy], fun y hy => List.mem_cons_of_mem _ (hl y hy), hf⟩

theorem len_eq {α : Type} (l : List α) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

/-! ## Packed vectors -/

theorem fld_pos : 0 < fld := by rw [fld_eq]; positivity
theorem hlf_pos : 0 < hlf := by rw [hlf_eq]; positivity
theorem fld_hlf : fld = hlf * hlf := by rw [fld_eq, hlf_eq, ← pow_add]

theorem lo_hi (p : ℕ) : lo p + hlf * hi p = p := Nat.mod_add_div p hlf
theorem lo_lt (p : ℕ) : lo p < hlf := Nat.mod_lt _ hlf_pos
theorem lo_zero : lo 0 = 0 := Nat.zero_mod _
theorem hi_zero : hi 0 = 0 := Nat.zero_div _
theorem lo_mk {a b : ℕ} (h : a < hlf) : lo (a + hlf * b) = a := by
  change (a + hlf * b) % hlf = a
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
theorem hi_mk {a b : ℕ} (h : a < hlf) : hi (a + hlf * b) = b := by
  change (a + hlf * b) / hlf = b
  rw [Nat.add_mul_div_left _ _ hlf_pos, Nat.div_eq_of_lt h, zero_add]
theorem hi_mono {p q : ℕ} (h : p ≤ q) : hi p ≤ hi q := Nat.div_le_div_right h
theorem pos_def (u : ℕ) : pos u = u % fld - u / fld := rfl
theorem ngt_def (u : ℕ) : ngt u = u / fld := rfl

/-- The vector that a packed vector stands for. -/
def un (u : ℕ) : V := ⟨lo (pos u), lo (ngt u), hi (pos u) + lo (ngt u), hi (ngt u) + lo (pos u)⟩

theorem un_x (u : ℕ) : (un u).x = lo (pos u) - lo (ngt u) := rfl
theorem un_y (u : ℕ) : (un u).y =
    ((hi (pos u) : ℝ) - hi (ngt u)) - (lo (pos u) - lo (ngt u)) := by
  simp only [un, V.y]; push_cast; ring

/-- `|x| ≤ (x + y)⁺ + (x + y)⁻` for the parts of a packed vector -/
def Fit (u : ℕ) : Prop := lo (pos u) + lo (ngt u) ≤ hi (pos u) + hi (ngt u)

/-- The four parts of a packed vector. -/
theorem parts {p m : ℕ} (h : p + m < fld) :
    pos (p + m + fld * m) = p ∧ ngt (p + m + fld * m) = m := by
  have h1 : (p + m + fld * m) % fld = p + m := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  have h2 : (p + m + fld * m) / fld = m := by
    rw [Nat.add_mul_div_left _ _ fld_pos, Nat.div_eq_of_lt h, zero_add]
  rw [pos_def, ngt_def, h1, h2]
  exact ⟨by omega, rfl⟩

theorem un_pk {a b c d : ℕ} (h : a + b + c + d < 2 ^ 127) :
    (un (pk a b c d)).x = a - b ∧ (un (pk a b c d)).y = c - d ∧ Fit (pk a b c d) ∧
      hi (pos (pk a b c d)) + hi (ngt (pk a b c d)) < hlf := by
  have hH : 2 ^ 127 + 2 ^ 127 = hlf := by rw [hlf_eq]; norm_num
  have h0 : pk a b c d = (a + hlf * (a + c)) + (b + hlf * (b + d)) + fld * (b + hlf * (b + d)) := by
    simp only [pk, Nat.add_eq, Nat.mul_eq]; ring
  have h1 : (a + hlf * (a + c)) + (b + hlf * (b + d)) < fld := by
    calc _ = (a + b) + hlf * (a + b + c + d) := by ring
      _ < hlf + hlf * (a + b + c + d) := by omega
      _ = hlf * (a + b + c + d + 1) := by ring
      _ ≤ hlf * hlf := Nat.mul_le_mul_left _ (by omega)
      _ = fld := fld_hlf.symm
  obtain ⟨p1, p2⟩ := parts h1
  rw [← h0] at p1 p2
  have ha : a < hlf := by omega
  have hb : b < hlf := by omega
  rw [Fit, un_x, un_y, p1, p2, lo_mk ha, lo_mk hb, hi_mk ha, hi_mk hb]
  refine ⟨rfl, by push_cast; ring, by omega, by omega⟩

/-- the size of a vector -/
def V.one (v : V) : ℕ := v.a + v.b + (v.c + v.d)
def Rot.Small (R : Rot) : Prop := R.m.one < 2 ^ 80
def V.Small (v : V) : Prop := v.one < 2 ^ 46

theorem rotU_eq (R : Rot) (v : V) : rotU R v =
    pk ((R.ap v).a - (R.ap v).b) ((R.ap v).b - (R.ap v).a) ((R.ap v).c - (R.ap v).d)
      ((R.ap v).d - (R.ap v).c) := by
  obtain ⟨⟨p, q, s, t⟩, r⟩ := R
  obtain ⟨a, b, c, d⟩ := v
  rfl

theorem un_rotU {R : Rot} {v : V} (hR : R.Small) (hv : v.Small) :
    (un (rotU R v)).x = (R.ap v).x ∧ (un (rotU R v)).y = (R.ap v).y ∧ Fit (rotU R v) ∧
      hi (pos (rotU R v)) + hi (ngt (rotU R v)) < hlf := by
  have h1 : (R.ap v).a + (R.ap v).b + ((R.ap v).c + (R.ap v).d) = R.m.one * v.one := by
    simp only [Rot.ap, V.one]; ring
  have h2 : R.m.one * v.one < 2 ^ 127 :=
    calc _ < 2 ^ 80 * 2 ^ 46 := Nat.mul_lt_mul'' hR hv
      _ < 2 ^ 127 := by norm_num
  have cast (a b : ℕ) : ((a - b : ℕ) : ℝ) - (b - a : ℕ) = a - b := by
    rcases le_total a b with h | h
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  obtain ⟨a1, a2, a3, a4⟩ := un_pk (a := (R.ap v).a - (R.ap v).b) (b := (R.ap v).b - (R.ap v).a)
    (c := (R.ap v).c - (R.ap v).d) (d := (R.ap v).d - (R.ap v).c) (by omega)
  rw [rotU_eq]
  exact ⟨by rw [a1, cast]; rfl, by rw [a2, cast]; rfl, a3, a4⟩

/-- A multiple of a label. -/
theorem par_spec {v u : ℕ} (h : par v u = true) (hu : Fit u)
    (hv : hi (pos v) + hi (ngt v) < hlf) :
    ∃ g : ℕ, (un v).x = g * (un u).x ∧ (un v).y = g * (un u).y := by
  have h' : (Nat.beq v (v / u * u) && Nat.blt (v / u * (u % fld)) fld) = true := by
    rw [← and_eq]; exact h
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h'
  obtain ⟨h1, h2⟩ := h'
  set g := v / u with hg
  have h3 : v = g * (u % fld) + fld * (g * (u / fld)) := by
    calc v = g * u := h1
      _ = g * (u % fld + fld * (u / fld)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  have h4 : v % fld = g * (u % fld) := by rw [h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
  have h5 : v / fld = g * (u / fld) := by
    rw [h3, Nat.add_mul_div_left _ _ fld_pos, Nat.div_eq_of_lt h2, zero_add]
  have hp : pos v = g * pos u := by rw [pos_def, pos_def, h4, h5, Nat.mul_sub]
  have hn : ngt v = g * ngt u := h5
  have split (p : ℕ) : g * p = g * lo p + hlf * (g * hi p) := by
    conv_lhs => rw [← lo_hi p]
    ring
  have low (p : ℕ) : g * hi p ≤ hi (g * p) := by
    rw [split p]
    change _ ≤ (g * lo p + hlf * (g * hi p)) / hlf
    rw [Nat.add_mul_div_left _ _ hlf_pos]; exact Nat.le_add_left _ _
  have h6 : g * (lo (pos u) + lo (ngt u)) < hlf := by
    calc _ ≤ g * (hi (pos u) + hi (ngt u)) := Nat.mul_le_mul_left _ hu
      _ = g * hi (pos u) + g * hi (ngt u) := by ring
      _ ≤ hi (pos v) + hi (ngt v) := by rw [hp, hn]; exact Nat.add_le_add (low _) (low _)
      _ < hlf := hv
  have h7 : g * lo (pos u) < hlf := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) h6
  have h8 : g * lo (ngt u) < hlf := lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) h6
  refine ⟨g, ?_, ?_⟩
  · rw [un_x, un_x, hp, hn, split (pos u), split (ngt u), lo_mk h7, lo_mk h8]; push_cast; ring
  · rw [un_y, un_y, hp, hn, split (pos u), split (ngt u), lo_mk h7, lo_mk h8, hi_mk h7, hi_mk h8]
    push_cast; ring

/-! ## Order of the labels -/

theorem cr_trans {u v w : V} {σ : ℝ} (hu : 0 < σ * u.x) (hv : 0 < σ * v.x) (hw : 0 < σ * w.x)
    (h1 : 0 < crR u v) (h2 : 0 < crR v w) : 0 < crR u w := by
  have hid : (σ * v.x) * crR u w = (σ * u.x) * crR v w + (σ * w.x) * crR u v := by
    simp only [crR]; ring
  have : 0 < (σ * v.x) * crR u w := by rw [hid]; positivity
  exact pos_of_mul_pos_right this hv.le

/-- Facing one side and turning counterclockwise. -/
def Turns (σ : ℝ) (l : List V) : Prop :=
  (∀ v ∈ l, 0 < σ * v.x) ∧ l.Pairwise (fun a b => 0 < crR a b)

/-- A label for the checker. -/
def IsLab (u : ℕ) : Prop := Fit u ∧ u < 2 ^ 512

/-- What the test of one label and of two consecutive labels must give. -/
structure Side (σ : ℝ) (ok : ℕ → Bool) (link : ℕ → ℕ → Bool) : Prop where
  lab : ∀ u, ok u = true → 0 < σ * (un u).x ∧ IsLab u
  next : ∀ u v, link u v = true → ok v = true ∧ (ok u = true → 0 < crR (un u) (un v))

theorem size_of {u : ℕ} (h : u / fld ≤ u % fld) (h0 : lo (pos u) + lo (ngt u) < hlf) :
    siz u = hi (pos u) + hi (ngt u) := by
  have h1 : u % fld = lo (pos u) + lo (ngt u) + hlf * (hi (pos u) + hi (ngt u)) := by
    calc u % fld = pos u + ngt u := by rw [pos_def, ngt_def]; omega
      _ = (lo (pos u) + hlf * hi (pos u)) + (lo (ngt u) + hlf * hi (ngt u)) := by rw [lo_hi, lo_hi]
      _ = _ := by ring
  change hi (u % fld) = _
  rw [h1, hi_mk h0]

theorem sideR : Side 1 okR linkR := by
  have ok (u : ℕ) (h : okR u = true) :
      lo (ngt u) = 0 ∧ 0 < lo (pos u) ∧ lo (pos u) ≤ siz u ∧ u < 2 ^ 512 := by
    have h' : (Nat.beq (lo (ngt u)) 0 && (Nat.blt 0 (lo (pos u)) && (Nat.ble (lo (pos u)) (siz u) &&
        Nat.blt u (2 ^ 512)))) = true := by rw [← and_eq, ← and_eq, ← and_eq]; exact h
    simpa only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] using h'
  refine ⟨fun u h => ?_, fun u v h => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ok u h
    have h5 : u / fld ≤ u % fld := by
      by_contra hlt
      have : pos u = 0 := by rw [pos_def]; omega
      rw [this, lo_zero] at h2; exact absurd h2 (lt_irrefl _)
    rw [size_of h5 (by rw [h1, add_zero]; exact lo_lt _)] at h3
    refine ⟨?_, by rw [Fit, h1]; exact h3, h4⟩
    rw [un_x, h1, one_mul]; push_cast; rw [sub_zero]; exact_mod_cast h2
  · have h' : (okR v && nextR u v) = true := by rw [← and_eq]; exact h
    simp only [Bool.and_eq_true] at h'
    refine ⟨h'.1, fun hu => ?_⟩
    have a := ok u hu
    have b := ok v h'.1
    have c : lo (pos u) * hi (ngt v) + hi (pos u) * lo (pos v) <
      lo (pos u) * hi (pos v) + hi (ngt u) * lo (pos v) := Nat.blt_eq.mp h'.2
    have c' : ((lo (pos u) * hi (ngt v) + hi (pos u) * lo (pos v) : ℕ) : ℝ) <
      ((lo (pos u) * hi (pos v) + hi (ngt u) * lo (pos v) : ℕ) : ℝ) := by exact_mod_cast c
    push_cast at c'
    rw [crR, un_x, un_x, un_y, un_y, a.1, b.1]
    push_cast; linarith

theorem sideL : Side (-1) okL linkL := by
  have ok (u : ℕ) (h : okL u = true) :
      lo (pos u) = 0 ∧ 0 < lo (ngt u) ∧ lo (ngt u) ≤ siz u ∧ u < 2 ^ 512 := by
    have h' : (Nat.beq (lo (pos u)) 0 && (Nat.blt 0 (lo (ngt u)) && (Nat.ble (lo (ngt u)) (siz u) &&
        Nat.blt u (2 ^ 512)))) = true := by rw [← and_eq, ← and_eq, ← and_eq]; exact h
    simpa only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] using h'
  refine ⟨fun u h => ?_, fun u v h => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ok u h
    refine ⟨?_, ?_, h4⟩
    · rw [un_x, h1]; push_cast
      have : (0 : ℝ) < lo (ngt u) := by exact_mod_cast h2
      linarith
    · rw [Fit, h1, zero_add]
      rcases le_total (u / fld) (u % fld) with h5 | h5
      · rwa [size_of h5 (by rw [h1, zero_add]; exact lo_lt _)] at h3
      · have : siz u ≤ hi (ngt u) := hi_mono h5
        omega
  · have h' : (okL v && nextL u v) = true := by rw [← and_eq]; exact h
    simp only [Bool.and_eq_true] at h'
    refine ⟨h'.1, fun hu => ?_⟩
    have a := ok u hu
    have b := ok v h'.1
    have c : lo (ngt u) * hi (pos v) + hi (ngt u) * lo (ngt v) <
      lo (ngt u) * hi (ngt v) + hi (pos u) * lo (ngt v) := Nat.blt_eq.mp h'.2
    have c' : ((lo (ngt u) * hi (pos v) + hi (ngt u) * lo (ngt v) : ℕ) : ℝ) <
      ((lo (ngt u) * hi (ngt v) + hi (pos u) * lo (ngt v) : ℕ) : ℝ) := by exact_mod_cast c
    push_cast at c'
    rw [crR, un_x, un_x, un_y, un_y, a.1, b.1]
    push_cast; linarith

section
variable {σ : ℝ} {ok : ℕ → Bool} {link : ℕ → ℕ → Bool} (S : Side σ ok link)
include S

theorem turnGo_spec (l : List ℕ) (u : ℕ) (hu : ok u = true) (h : turnGo link l u = true) :
    (Turns σ (l.map un) ∧ ∀ v ∈ l, IsLab v) ∧ ∀ v ∈ l, 0 < crR (un u) (un v) := by
  induction l generalizing u with
  | nil => exact ⟨⟨⟨by simp, by simp⟩, by simp⟩, by simp⟩
  | cons v l ih =>
    have h' : (link u v && turnGo link l v) = true := by rw [← and_eq]; exact h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨hv, h1⟩ := S.next u v h'.1
    obtain ⟨⟨h2, h3⟩, h4⟩ := ih v hv h'.2
    obtain ⟨p1, p2⟩ := S.lab v hv
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun w hw => ?_⟩
    · simpa using ⟨p1, by simpa using h2.1⟩
    · rw [List.map_cons]
      exact List.pairwise_cons.mpr ⟨by simpa using h4, h2.2⟩
    · simpa using ⟨p2, h3⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact h1 hu
      · exact cr_trans (S.lab u hu).1 p1 (h2.1 _ (List.mem_map_of_mem hw)) (h1 hu) (h4 w hw)

theorem turn_spec {l : List ℕ} (h : turn ok link l = true) :
    Turns σ (l.map un) ∧ ∀ v ∈ l, IsLab v := by
  cases l with
  | nil => exact ⟨⟨by simp, by simp⟩, by simp⟩
  | cons u l =>
    have h' : (ok u && turnGo link l u) = true := by rw [← and_eq]; exact h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨h2, h3⟩, h4⟩ := turnGo_spec S l u h'.1 h'.2
    obtain ⟨p1, p2⟩ := S.lab u h'.1
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simpa using ⟨p1, by simpa using h2.1⟩
    · rw [List.map_cons]
      exact List.pairwise_cons.mpr ⟨by simpa using h4, h2.2⟩
    · simpa using ⟨p2, h3⟩

end

/-! ## All labels in one number -/

/-- The labels as a list. -/
def labs (R L : List ℕ) : List ℕ := dn :: 2 * dn :: (R ++ hlf :: L)

theorem glue_append (z : ℕ) (l m : List ℕ) : glue (glue z m) l = glue z (l ++ m) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    change u + (glue (glue z m) l) <<< 512 = u + (glue z (l ++ m)) <<< 512
    rw [ih]

theorem labels_glue (R L : List ℕ) : labels R L = tag (glue 0 (labs R L)) := by
  have h1 : glue 0 (labs R L) = dn + (2 * dn + (glue 0 (R ++ hlf :: L)) <<< 512) <<< 512 := rfl
  have h2 : labels R L = tag ((dn + (2 * dn) <<< 512) + (glue (glue 0 (hlf :: L)) R) <<< 1024) := rfl
  rw [h1, h2, glue_append]
  have h3 (a b c : ℕ) : a + b <<< 512 + c <<< 1024 = a + (b + c <<< 512) <<< 512 := by
    have h4 : (2 : ℕ) ^ 1024 = 2 ^ 512 * 2 ^ 512 := by rw [← pow_add]
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, h4]
    generalize 2 ^ 512 = P
    ring
  rw [h3]

theorem digit_zero {u g : ℕ} (h : u < 2 ^ 512) : (u + g <<< 512) % 2 ^ 512 = u := by
  rw [Nat.shiftLeft_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
theorem digit_succ {u g z : ℕ} (h : u < 2 ^ 512) :
    (u + g <<< 512) >>> (512 * (z + 1)) = g >>> (512 * z) := by
  rw [show 512 * (z + 1) = 512 + 512 * z by ring, Nat.shiftRight_add]
  congr 1
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt h, zero_add]

theorem glue_digit (l : List ℕ) (hl : ∀ u ∈ l, u < 2 ^ 512) (z : ℕ) :
    (glue 0 l >>> (512 * z)) % 2 ^ 512 = nth l 0 z := by
  induction l generalizing z with
  | nil => simp [glue, nth]
  | cons u l ih =>
    have hu := hl u (by simp)
    change ((u + (glue 0 l) <<< 512) >>> (512 * z)) % 2 ^ 512 = _
    cases z with
    | zero => rw [Nat.mul_zero, Nat.shiftRight_zero, digit_zero hu]; rfl
    | succ z => rw [digit_succ hu, ih (fun u h => hl u (by simp [h]))]; rfl

theorem hlf_un : pos hlf = hlf ∧ ngt hlf = 0 := by
  have h : hlf < fld := by rw [hlf_eq, fld_eq]; norm_num
  have := parts (p := hlf) (m := 0) (by simpa using h)
  simpa using this
theorem mul_dn (k : ℕ) (hk : k ≤ 2) : pos (k * dn) = 0 ∧ ngt (k * dn) = hlf * k := by
  have h : 0 + hlf * k < fld := by
    calc _ = hlf * k := zero_add _
      _ ≤ hlf * 2 := Nat.mul_le_mul_left _ hk
      _ < fld := by rw [hlf_eq, fld_eq]; norm_num
  have := parts h
  have e : k * dn = 0 + hlf * k + fld * (hlf * k) := by
    change k * (hlf + fld * hlf) = _
    ring
  rwa [← e] at this

theorem lo_mul (k : ℕ) : lo (hlf * k) = 0 := Nat.mul_mod_right _ _
theorem hi_mul (k : ℕ) : hi (hlf * k) = k := Nat.mul_div_cancel_left _ hlf_pos

theorem un_top : un hlf = ⟨0, 0, 1, 0⟩ := by
  have h1 := lo_mul 1
  have h2 := hi_mul 1
  rw [mul_one] at h1 h2
  simp only [un, hlf_un.1, hlf_un.2, h1, h2, lo_zero, hi_zero]
theorem un_dn (k : ℕ) (hk : k ≤ 2) : un (k * dn) = ⟨0, 0, 0, k⟩ := by
  simp only [un, (mul_dn k hk).1, (mul_dn k hk).2, lo_mul, hi_mul, lo_zero, hi_zero]; simp
theorem un_zero : un 0 = ⟨0, 0, 0, 0⟩ := by simpa using un_dn 0 (by norm_num)

theorem un_dn1 : un dn = ⟨0, 0, 0, 1⟩ := by
  have := un_dn 1 (by norm_num)
  rwa [one_mul] at this
theorem un_dn2 : un (2 * dn) = ⟨0, 0, 0, 2⟩ := un_dn 2 le_rfl

theorem lab_top : IsLab hlf := by
  refine ⟨?_, by rw [hlf_eq]; norm_num⟩
  have h1 := lo_mul 1
  rw [mul_one] at h1
  rw [Fit, hlf_un.1, hlf_un.2, h1, lo_zero]; exact Nat.zero_le _
theorem lab_dn (k : ℕ) (hk : k ≤ 2) : IsLab (k * dn) := by
  refine ⟨?_, ?_⟩
  · rw [Fit, (mul_dn k hk).1, (mul_dn k hk).2, lo_mul, lo_zero]; exact Nat.zero_le _
  · calc k * dn ≤ 2 * (hlf + fld * hlf) := Nat.mul_le_mul_right _ hk
      _ < 2 ^ 512 := by rw [hlf_eq, fld_eq]; norm_num

section
variable {R L : List ℕ} (hR : ∀ v ∈ R, IsLab v) (hL : ∀ v ∈ L, IsLab v)
include hR hL

theorem labs_lab : ∀ v ∈ labs R L, IsLab v := by
  intro v hv
  simp only [labs, List.mem_cons, List.mem_append] at hv
  rcases hv with rfl | rfl | h | rfl | h
  · simpa using lab_dn 1 (by norm_num)
  · exact lab_dn 2 le_rfl
  · exact hR v h
  · exact lab_top
  · exact hL v h

theorem lbl_eq (z : ℕ) : lbl (labels R L) z = nth (labs R L) 0 z := by
  rw [← glue_digit _ (fun u h => (labs_lab hR hL u h).2), labels_glue]
  change ((glue 0 (labs R L) % 2305843009213693951 + (glue 0 (labs R L)) <<< 512) >>>
    (512 * (z + 1))) % 2 ^ 512 = _
  rw [digit_succ (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))]

theorem lbl_fit (z : ℕ) : Fit (lbl (labels R L) z) := by
  rw [lbl_eq hR hL]
  rcases nth_mem_or (labs R L) 0 z with h | h
  · exact (labs_lab hR hL _ h).1
  · rw [h]; simpa using (lab_dn 0 (by norm_num)).1

end

theorem labs_length (R L : List ℕ) : (labs R L).length = R.length + L.length + 3 := by
  simp [labs]; omega
theorem nth_zero {α : Type} (x : α) (l : List α) (z : α) : nth (x :: l) z 0 = x := rfl
theorem nth_one {α : Type} (x y : α) (l : List α) (z : α) : nth (x :: y :: l) z 1 = y := rfl
theorem labs_zero (R L : List ℕ) : nth (labs R L) 0 0 = dn := by rw [labs, nth_zero]
theorem labs_one (R L : List ℕ) : nth (labs R L) 0 1 = 2 * dn := by rw [labs, nth_one]
theorem labs_right (R L : List ℕ) (i : ℕ) (h : i < R.length) : nth (labs R L) 0 (i + 2) = R[i] := by
  rw [nth_getElem _ _ _ (by rw [labs_length]; omega)]
  simp [labs, List.getElem_append_left h]
theorem labs_top (R L : List ℕ) : nth (labs R L) 0 (R.length + 2) = hlf := by
  rw [nth_getElem _ _ _ (by rw [labs_length]; omega)]
  simp [labs]
theorem labs_left (R L : List ℕ) (j : ℕ) (h : j < L.length) :
    nth (labs R L) 0 (R.length + 3 + j) = L[j] := by
  rw [nth_getElem _ _ _ (by rw [labs_length]; omega)]
  have h1 : R.length + 3 + j = R.length + (j + 1) + 2 := by omega
  simp only [h1, labs, List.getElem_cons_succ]
  rw [List.getElem_append_right (by omega)]
  simp

end

end MoserWorm.Polygon

end
