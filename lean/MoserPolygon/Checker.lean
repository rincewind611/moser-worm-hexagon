module

public import Mathlib.Data.Nat.Notation
import Mathlib.Tactic

/-!
# The checker

The kernel of Lean checks `Tree.checkPart … = true` by computation. It multiplies and adds natural
numbers fast, also when they are very long, but every other step is slow. Therefore small
data are packed into single numbers, and one long number holds all partial sums of the forces.
Loops are written with recursors. The kernel remembers the value of a closed term, so terms that
return often (`aft z`, `rotU R v`) cost little.

* A vector `⟨a, b, c, d⟩` of type `V` stands for `(a - b, c - d)`.
* A *packed* vector `u` stands for the two numbers `pos u = x⁺ + (x⁺ + y⁺) 2 ^ 128` and
  `ngt u = x⁻ + (x⁻ + y⁻) 2 ^ 128`. It is the number `pos u + ngt u + ngt u * 2 ^ 256`. The lowest
  bits of different directions are different then, which the kernel needs to find earlier results.
* A label is a direction, as a packed vector. The special labels `(0,-1)`, `(0,-2)` and `(0,1)`
  stand for the two floor contacts and the top contact.
* A balanced set of sides is a `Br`: a bound `G` and the scaled normals of the sides in the set.
* A long number has fields of `256` bits.
-/

@[expose] public section

namespace MoserWorm.Polygon

structure V where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving Repr, Inhabited

noncomputable section

/-! ## Small tools for the kernel -/

/-- `x && y` -/
local notation:35 x " &&& " y:35 => Bool.rec (motive := fun _ => Bool) false y x

def nth {α : Type} (l : List α) (z : α) : ℕ → α :=
  List.rec (motive := fun _ => ℕ → α) (fun _ => z)
    (fun x _ ih i => Nat.rec (motive := fun _ => α) x (fun j _ => ih j) i) l

/-- `f x`. The kernel computes the number `x` before it goes on with `f`. -/
def now (x : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun n _ => f (Nat.succ n)) x

/-- `f x l` for entry `i` of a list, where `l` is the list from that entry on. `false` if there is no
such entry. -/
def from' {α : Type} (l : List α) : ℕ → (α → List α → Bool) → Bool :=
  List.rec (motive := fun _ => ℕ → (α → List α → Bool) → Bool) (fun _ _ => false)
    (fun x l ih i f => Nat.rec (motive := fun _ => Bool) (f x (x :: l)) (fun j _ => ih j f) i) l

def len {α : Type} (l : List α) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l

/-! ## Long numbers -/

/-- size of a field -/
def fld : ℕ := Nat.pow 2 256
/-- size of half a field -/
def hlf : ℕ := Nat.pow 2 128
/-- highest bit of a field -/
def top : ℕ := Nat.pow 2 255
/-- bound for all sums of forces -/
def off : ℕ := Nat.pow 2 112
/-- `1` in `k` fields -/
def one (k : ℕ) : ℕ := Nat.div (Nat.sub (Nat.pow fld k) 1) (Nat.sub fld 1)
/-- `1` in the fields for the sums after contact `z`, and in the last field. The number in field `0`
has no meaning. It only keeps the lowest bits of different numbers different, because
the kernel uses those to find earlier results. -/
def aft (z : ℕ) : ℕ :=
  Nat.add (Nat.succ z) (Nat.shiftLeft (one (Nat.sub 65 z)) (Nat.mul 256 (Nat.add z 2)))
/-- `1` in the fields for the sums before contact `z`, and in the last field -/
def bef (z : ℕ) : ℕ :=
  Nat.add (Nat.mul 64 (Nat.succ z)) (Nat.shiftLeft (Nat.add (one (Nat.succ z)) (Nat.pow fld 65)) 256)

/-! ## Packed vectors -/

def ngt (u : ℕ) : ℕ := Nat.div u fld
def pos (u : ℕ) : ℕ := Nat.sub (Nat.mod u fld) (Nat.div u fld)
def lo (p : ℕ) : ℕ := Nat.mod p hlf
def hi (p : ℕ) : ℕ := Nat.div p hlf
/-- the size of a packed vector -/
def siz (u : ℕ) : ℕ := hi (Nat.mod u fld)

/-- `(a - b, c - d)` as a packed vector -/
def pk (a b c d : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.add a b) (Nat.mul hlf (Nat.add (Nat.add a c) (Nat.add b d))))
    (Nat.mul fld (Nat.add b (Nat.mul hlf (Nat.add b d))))
def red (a b c d : ℕ) : ℕ := pk (Nat.sub a b) (Nat.sub b a) (Nat.sub c d) (Nat.sub d c)

/-- The rotation with cosine `(a - b) / r` and sine `(c - d) / r`. -/
structure Rot where
  m : V
  r : ℕ
  deriving Inhabited

/-- positive and negative part of the inner product -/
def dtP (u v : V) : ℕ :=
  Nat.add (Nat.add (Nat.mul u.a v.a) (Nat.mul u.b v.b)) (Nat.add (Nat.mul u.c v.c) (Nat.mul u.d v.d))
def dtN (u v : V) : ℕ :=
  Nat.add (Nat.add (Nat.mul u.a v.b) (Nat.mul u.b v.a)) (Nat.add (Nat.mul u.c v.d) (Nat.mul u.d v.c))

def Rot.ok (R : Rot) : Bool :=
  Nat.ble 1 R.r && Nat.beq (dtP R.m R.m) (Nat.add (Nat.mul R.r R.r) (dtN R.m R.m)) &&
    Nat.blt (Nat.add (Nat.add R.m.a R.m.b) (Nat.add R.m.c R.m.d)) (Nat.pow 2 80)

/-- The rotated vector, multiplied by `r` and packed. -/
def rotU (R : Rot) (v : V) : ℕ :=
  V.rec (motive := fun _ => ℕ) (fun p q s t => V.rec (motive := fun _ => ℕ) (fun a b c d =>
    red (Nat.add (Nat.add (Nat.mul p a) (Nat.mul q b)) (Nat.add (Nat.mul s d) (Nat.mul t c)))
      (Nat.add (Nat.add (Nat.mul p b) (Nat.mul q a)) (Nat.add (Nat.mul s c) (Nat.mul t d)))
      (Nat.add (Nat.add (Nat.mul s a) (Nat.mul t b)) (Nat.add (Nat.mul p c) (Nat.mul q d)))
      (Nat.add (Nat.add (Nat.mul s b) (Nat.mul t a)) (Nat.add (Nat.mul p d) (Nat.mul q c)))) v) R.m

/-! ## Balanced sets -/

/-- A balanced set of (at most) three sides: the sum of the normals `u`, `v`, `w` is zero. -/
structure Br where
  G : ℕ
  u : V
  v : V
  w : V
  deriving Inhabited

/-- A selected rotation with the number of its branch. -/
abbrev Sel := Rot × ℕ

/-! ## Labels -/

/-- A right-facing label. -/
def okR (u : ℕ) : Bool :=
  Nat.beq (lo (ngt u)) 0 &&& Nat.blt 0 (lo (pos u)) &&& Nat.ble (lo (pos u)) (siz u) &&& Nat.blt u (Nat.pow 2 512)
/-- A left-facing label. -/
def okL (u : ℕ) : Bool :=
  Nat.beq (lo (pos u)) 0 &&& Nat.blt 0 (lo (ngt u)) &&& Nat.ble (lo (ngt u)) (siz u) &&& Nat.blt u (Nat.pow 2 512)
/-- The right-facing label `v` comes after `u`, counterclockwise. -/
def nextR (u v : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (lo (pos u)) (hi (ngt v))) (Nat.mul (hi (pos u)) (lo (pos v))))
    (Nat.add (Nat.mul (lo (pos u)) (hi (pos v))) (Nat.mul (hi (ngt u)) (lo (pos v))))
def nextL (u v : ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul (lo (ngt u)) (hi (pos v))) (Nat.mul (hi (ngt u)) (lo (ngt v))))
    (Nat.add (Nat.mul (lo (ngt u)) (hi (ngt v))) (Nat.mul (hi (pos u)) (lo (ngt v))))

/-- `v` is good and comes after `u`. -/
def linkR (u v : ℕ) : Bool := okR v &&& nextR u v
def linkL (u v : ℕ) : Bool := okL v &&& nextL u v

/-- All labels are good and turn counterclockwise, starting after `u`. -/
def turnGo (link : ℕ → ℕ → Bool) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun v _ ih u => link u v &&& ih v) l
def turn (ok : ℕ → Bool) (link : ℕ → ℕ → Bool) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun v l _ => ok v &&& turnGo link l v) l

/-- The labels in `l`, with `z` after them, as one number with `512` bits for each. -/
def glue (z : ℕ) (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) z (fun u _ ih => Nat.add u (Nat.shiftLeft ih 512)) l
/-- `A` after a number of `512` bits that depends on `A`. It keeps the lowest bits different. -/
def tag (A : ℕ) : ℕ := Nat.add (Nat.mod A 2305843009213693951) (Nat.shiftLeft A 512)
/-- the direction `(0, -1)` -/
def dn : ℕ := Nat.add hlf (Nat.mul fld hlf)
/-- All labels in boundary order: `P₋`, `P₊`, those in `R`, `P₀`, those in `L`. -/
def labels (R L : List ℕ) : ℕ :=
  tag (Nat.add (Nat.add dn (Nat.shiftLeft (Nat.mul 2 dn) 512))
    (Nat.shiftLeft (glue (Nat.add hlf (Nat.shiftLeft (glue 0 L) 512)) R) 1024))
/-- Label `z`. -/
def lbl (A z : ℕ) : ℕ := Nat.mod (Nat.shiftRight A (Nat.mul 512 (Nat.succ z))) (Nat.pow 2 512)

/-! ## A final case -/

/-- Contact `i` is at least as far as contact `j` in direction `i`, with weight `w`. -/
structure Sup where
  i : ℕ
  j : ℕ
  w : ℕ

/-- One inequality for a balanced set. -/
structure Row where
  /-- number of rotations to go back on the path, counted from the previous inequality -/
  e : ℕ
  /-- `0` for the selected set, `q + 1` for the earlier set `q` -/
  k : ℕ
  /-- weight -/
  w : ℕ
  /-- contacts for the three normals -/
  x : ℕ
  y : ℕ
  z : ℕ

/-- A final case. -/
structure Leaf where
  /-- the right-facing labels in boundary order -/
  R : List ℕ
  /-- the left-facing labels in boundary order -/
  L : List ℕ
  sup : List Sup
  /-- the second floor contact is not to the left of the first one, with this weight -/
  flo : ℕ
  row : List Row
  /-- `a + 64 b + 4096 q`: contact `a` is visited before contact `b`, by comparison `q` -/
  pr : List ℕ
  /-- `32` bits for each partial sum: the entries of `pr` that exclude later sums -/
  ex : ℕ

/-- `1` for the number of a contact, `0` for numbers that are too large -/
def gd (z : ℕ) : ℕ := Nat.sub 1 (Nat.div z 64)

/-- The inequality `u · (P i - P j) ≥ 0`. -/
def supT (u i j w : ℕ) : ℕ :=
  Nat.mul (Nat.mul w (Nat.mul (gd i) (gd j))) (Nat.add (Nat.mul (pos u) (Nat.add (aft i) (bef j))) (Nat.mul (ngt u) (Nat.add (bef i) (aft j))))
def supAll (A : ℕ) (l : List Sup) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun s _ ih =>
    Nat.add (Sup.rec (motive := fun _ => ℕ) (fun i j w => supT (lbl A i) i j w) s) ih) l

/-- The force `u` on contact `z`. -/
def plu (u z : ℕ) : ℕ := Nat.add (Nat.mul (pos u) (aft z)) (Nat.mul (ngt u) (bef z))
/-- The force `-u` on contact `z`. -/
def mns (u z : ℕ) : ℕ := Nat.add (Nat.mul (ngt u) (aft z)) (Nat.mul (pos u) (bef z))

/-- `v` is a multiple of the label `u`. -/
def par (v u : ℕ) : Bool :=
  Nat.beq v (Nat.mul (Nat.div v u) u) &&& Nat.blt (Nat.mul (Nat.div v u) (Nat.mod u fld)) fld

/-- Add an inequality. `Z` is the sum of the forces, and the sum of the bounds is `g - m`. -/
def strict (A w x y z : ℕ) (R : Rot) (b : Br) (Z g m : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  Br.rec (motive := fun _ => Bool) (fun G a b c =>
    par (rotU R a) (lbl A x) &&& par (rotU R b) (lbl A y) &&& par (rotU R c) (lbl A z) &&&
    f (Nat.add Z (Nat.mul w (Nat.add (plu (rotU R a) x) (Nat.add (plu (rotU R b) y) (plu (rotU R c) z)))))
      (Nat.add g (Nat.mul w (Nat.mul R.r G))) m) b
def weak (w x y z : ℕ) (R : Rot) (b : Br) (Z g m : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  Br.rec (motive := fun _ => Bool) (fun G a b c =>
    f (Nat.add Z (Nat.mul w (Nat.add (mns (rotU R a) x) (Nat.add (mns (rotU R b) y) (mns (rotU R c) z)))))
      g (Nat.add m (Nat.mul w (Nat.mul R.r G)))) b
def addRow (B : List Br) (A k w x y z : ℕ) (s : Sel) (Z g m : ℕ) (f : ℕ → ℕ → ℕ → Bool) : Bool :=
  Prod.rec (motive := fun _ => Bool) (fun R n => Nat.rec (motive := fun _ => Bool)
    (strict A w x y z R (nth B default n) Z g m f)
    (fun q _ => Nat.blt q n &&& weak w x y z R (nth B default q) Z g m f) k) s
def rowAll (B : List Br) (A : ℕ) (l : List Row) :
    List Sel → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool :=
  List.rec (motive := fun _ => List Sel → ℕ → ℕ → ℕ → (ℕ → ℕ → ℕ → Bool) → Bool)
    (fun _ Z g m f => f Z g m)
    (fun x _ ih p Z g m f => Row.rec (motive := fun _ => Bool) (fun e k w x y z =>
      from' p e fun s p => addRow B A k (Nat.mul w (Nat.mul (gd x) (Nat.mul (gd y) (gd z)))) x y z s Z g m fun Z g m => ih p Z g m f) x) l

/-- Comparison `s`: contact `a` is visited before contact `b`. -/
def priorOK (A n : ℕ) (prior : List (ℕ × ℕ)) (l : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun s _ ih =>
    Nat.blt (Nat.mod s 64) n &&& Nat.blt (Nat.mod (Nat.div s 64) 64) n &&&
    Prod.rec (motive := fun _ => Bool) (fun u v => Nat.beq u (lbl A (Nat.mod s 64)) &&&
      Nat.beq v (lbl A (Nat.mod (Nat.div s 64) 64)) &&& ih) (nth prior (0, 0) (Nat.div s 4096))) l

/-! ### The length test

`X` and `Y` hold the partial sums `i, i + 1, …, n`, one in each field. The number of sums after sum
`i` is `c`, so `i = n - c`. -/

/-- The fields of the later sums `j` with `i ≤ a < j` for which `i ≤ b < j` is false. -/
def rng (i c a b : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) 0 (Nat.mul top (Nat.sub
    (one (Bool.rec (motive := fun _ => ℕ) (Nat.sub b i) c (Nat.blt b i))) (one (Nat.sub a i)))) (Nat.ble i a)
/-- With `co` the contacts between two sums are those that are not yet visited, otherwise the
visited ones. -/
def mark (co : Bool) (i c s : ℕ) : ℕ :=
  Bool.rec (motive := fun _ => ℕ) (rng i c (Nat.mod (Nat.div s 64) 64) (Nat.mod s 64))
    (rng i c (Nat.mod s 64) (Nat.mod (Nat.div s 64) 64)) co
/-- Mark the later sums that a comparison excludes. The last four bits of `x` give the number of
comparisons, the next ones their places in `pr`. -/
def marks (pr : List ℕ) (co : Bool) (i c x F : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => F)
    (fun _ ih x => Nat.lor (mark co i c (nth pr 0 (Nat.mod x 16))) (ih (Nat.div x 16))) (Nat.mod x 16) (Nat.div x 16)

/-- `x² + y²` -/
def sq (x y : ℕ) : ℕ := Nat.add (Nat.mul x x) (Nat.mul y y)
/-- The highest bit is set in the fields of `m`. -/
def has (F m : ℕ) : Bool := Nat.beq (Nat.land F m) m

/-- Compare a sum `(x, y)` with norm `q` and the later ones in `X`, `Y`, with norms `N`. The first `m`
of them must be near or excluded. -/
def near (pr : List ℕ) (co : Bool) (n K c m ex x y q X Y N : ℕ) : Bool :=
  has (marks pr co (Nat.sub n c) c ex
    (Nat.sub (Nat.add (Nat.mul K (one c)) (Nat.mul 2 (Nat.add (Nat.mul x X) (Nat.mul y Y))))
      (Nat.add N (Nat.mul q (one c))))) (Nat.mul top (one m))

/-- One sum. `ih` treats the later sums and gives the long number with their norms to its
argument. -/
def rowT (pr : List ℕ) (co : Bool) (n K ex c m : ℕ) (ih : ℕ → ℕ → (ℕ → Bool) → Bool) (x y : ℕ)
    (f : ℕ → Bool) (X Y : ℕ) : Bool :=
  ih X Y fun N => near pr co n K c m (Nat.mod (Nat.shiftRight ex (Nat.mul 32 c)) (Nat.pow 2 32))
    x y (sq x y) X Y N &&& f (Nat.add (sq x y) (Nat.shiftLeft N 256))

/-- Test `k` sums. There are `d` more sums after these, for which `g` is used. With `all` the sums are
compared with all later ones, otherwise with those of the same group. -/
def rows (pr : List ℕ) (co : Bool) (n K ex d : ℕ) (g : ℕ → ℕ → (ℕ → Bool) → Bool) (k : ℕ) :
    ℕ → ℕ → (ℕ → Bool) → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → (ℕ → Bool) → Bool) g (fun j ih X Y f =>
    now (Nat.shiftRight X 256) fun X' => now (Nat.shiftRight Y 256) fun Y' =>
      rowT pr co n K ex (Nat.add j d) j ih (Nat.mod X fld) (Nat.mod Y fld) f X' Y') k

/-- All partial sums: sum `1`, the sums `2, …, r + 2`, and the last `l + 1` ones. -/
def lengthOK (pr : List ℕ) (K r l n ex X Y : ℕ) : Bool :=
  now (Nat.shiftRight X 256) fun X' => now (Nat.shiftRight Y 256) fun Y' =>
    rowT pr true n K ex (Nat.sub n 1) (Nat.sub n 1)
      (rows pr true n K ex (Nat.succ l) (rows pr false n K ex 0 (fun _ _ f => f 0) (Nat.succ l)) (Nat.succ r))
      (Nat.mod X fld) (Nat.mod Y fld) (fun _ => true) X' Y'

/-- `(t² - 1) / D²` -/
def lim (D t : ℕ) : ℕ := Nat.div (Nat.sub (Nat.mul t t) 1) (Nat.mul D D)
/-- The low halves of the first `n + 1` fields. -/
def low (n Z : ℕ) : ℕ := Nat.land Z (Nat.mul (Nat.sub hlf 1) (one (Nat.succ n)))

/-- The test of the sum of all inequalities. -/
def final (D : ℕ) (pr : List ℕ) (r l n ex t Z : ℕ) : Bool :=
  Nat.blt (Nat.shiftRight Z 16768) off &&&
  Nat.beq (Nat.shiftRight (Nat.mod Z (Nat.pow fld 65)) (Nat.mul 256 n))
    (Nat.mul (Nat.mod Z fld) (one (Nat.sub 65 n))) &&&
  Nat.blt 0 t &&& Nat.blt (lim D t) (Nat.pow 2 254) &&&
  now (Nat.add top (lim D t)) fun K => now (Nat.shiftRight (low n Z) 256) fun X =>
  now (Nat.shiftRight (Nat.sub (Nat.add (low n (Nat.shiftRight Z 128)) (Nat.mul off (one (Nat.succ n)))) (low n Z)) 256)
    fun Y => lengthOK pr K r l n ex X Y

def check1 (D : ℕ) (B : List Br) (p : List Sel) (prior : List (ℕ × ℕ)) (sup : List Sup) (flo : ℕ)
    (row : List Row) (pr : List ℕ) (ex r l n A : ℕ) : Bool :=
  Nat.blt n 64 &&& priorOK A n prior pr &&&
  rowAll B A row p (Nat.add (supAll A sup) (supT (Nat.succ hlf) 1 0 flo)) 0 0 fun Z g m =>
    now (Nat.shiftRight Z 256) (final D pr r l n ex (Nat.sub g m))

def Leaf.check (D : ℕ) (B : List Br) (p : List Sel) (prior : List (ℕ × ℕ)) (l : Leaf) : Bool :=
  Leaf.rec (motive := fun _ => Bool) (fun R L sup flo row pr ex =>
    turn okR linkR R &&& turn okL linkL L &&&
    now (len R) fun r => now (len L) fun l => now (Nat.add (Nat.add r l) 3) fun n =>
    now (labels R L) (check1 D B p prior sup flo row pr ex r l n)) l

/-! ## The case tree -/

/-- The case tree. The children of `rot` form a list made of `cons` and `nil`. -/
inductive Tree where
  | leaf (l : Leaf)
  /-- a subtree that is checked elsewhere -/
  | hole
  | cmp (u v : ℕ) (a b : Tree)
  | rot (R : Rot) (kids : Tree)
  | cons (a : Tree) (rest : Tree)
  | nil

/-- Check a subtree that is reached by the rotations `p` and the comparisons `prior`. With
`some (R, k)` it is the list of the children of the rotation `R` from branch `k` on. -/
def Tree.check (D : ℕ) (B : List Br) (t : Tree) : Option Sel → List Sel → List (ℕ × ℕ) → Bool :=
  Tree.rec (motive := fun _ => Option Sel → List Sel → List (ℕ × ℕ) → Bool)
    (fun l m p prior => Option.rec (motive := fun _ => Bool) (l.check D B p prior) (fun _ => false) m)
    (fun m _ _ => Option.rec (motive := fun _ => Bool) true (fun _ => false) m)
    (fun u v _ _ iha ihb m p prior => Option.rec (motive := fun _ => Bool)
      (iha none p ((u, v) :: prior) &&& ihb none p ((v, u) :: prior)) (fun _ => false) m)
    (fun R _ ih m p prior => Option.rec (motive := fun _ => Bool)
      (ih (some (R, 0)) p prior) (fun _ => false) m)
    (fun _ _ iha ihr m p prior => Option.rec (motive := fun _ => Bool) false
      (fun s => iha none (s :: p) prior &&& ihr (some (s.1, Nat.succ s.2)) p prior) m)
    (fun m _ _ => Option.rec (motive := fun _ => Bool) false (fun s => Nat.beq s.2 (len B)) m) t

/-- All rotations in a tree are good. -/
def Tree.good (t : Tree) : Bool :=
  Tree.rec (motive := fun _ => Bool) (fun _ => true) true (fun _ _ _ _ a b => a &&& b)
    (fun R _ a => R.ok &&& a) (fun _ _ a b => a &&& b) true t

def Tree.checkPart (D : ℕ) (B : List Br) (t : Tree) (p : List Sel) (prior : List (ℕ × ℕ)) : Bool :=
  t.good &&& t.check D B none p prior

/-! The sizes, as powers. After this the long constants are hidden from the elaborator. -/

theorem fld_eq : fld = 2 ^ 256 := rfl
theorem hlf_eq : hlf = 2 ^ 128 := rfl
theorem off_eq : off = 2 ^ 112 := rfl
theorem top_eq : top = 2 ^ 255 := rfl
theorem one_def (k : ℕ) : one k = (fld ^ k - 1) / (fld - 1) := rfl

attribute [irreducible] fld hlf off top one

end

end MoserWorm.Polygon

end
