module

public import MoserPolygon.Shape
public meta import Lean

/-!
# Reading the case tree

The case tree is cut into pieces. The commands below read the pieces from text files and build the
terms that the kernel checks. Nothing here needs to be trusted: a mistake would only make the
kernel reject a proof. `tools/convert.py` describes the files.
-/

public meta section

namespace MoserWorm.Polygon.Load

open Lean Elab Command Meta

def nat (n : Nat) : Expr := mkRawNatLit n
def tNat : Expr := mkConst ``Nat
def prod (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) a b
def pair (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) a b x y
def list (t : Expr) : List Expr → Expr :=
  let c := mkApp (mkConst ``List.cons [Level.zero]) t
  let e := mkApp (mkConst ``List.nil [Level.zero]) t
  fun l => l.foldr (fun x s => mkApp2 c x s) e
def tNN : Expr := prod tNat tNat
def tSel : Expr := prod (mkConst ``Rot) tNat
def lNat := list tNat
def lRow := list (mkConst ``Row)
def lSup := list (mkConst ``Sup)
def cRow : Expr := mkConst ``Row.mk
def cSup : Expr := mkConst ``Sup.mk
def cLeaf : Expr := mkConst ``Leaf.mk
def cTree : Expr := mkConst ``Tree.leaf
def small : Array Expr := (Array.range 79).map nat

/-- A rotation with its cosine and sine. -/
structure Turn where
  c : Int
  s : Int
  e : Expr
  deriving Inhabited

/-- A selected rotation with the labels of its branch. -/
structure Step where
  sel : Expr
  lab : Array Expr
  deriving Inhabited

abbrev Path := List Step

structure S where
  tok : Array Substring.Raw
  pos : Nat := 0
  /-- the balanced sets -/
  sets : Array (Array (Int × Int)) := #[]
  /-- the small numbers of a line, one character each -/
  chr : ByteArray := .empty
  at_ : Nat := 0

abbrev P := StateM S

def next : P Substring.Raw := modifyGet fun s => (s.tok[s.pos]!, { s with pos := s.pos + 1 })
def num : P Int := do return (← next).toString.toInt!
/-- A natural number, where `12e3` stands for `12000`. -/
def nm : P Nat := do
  match (← next).toString.splitOn "e" with
  | [a] => return a.toNat!
  | [a, b] => return a.toNat! * 10 ^ b.toNat!
  | _ => return 0
/-- a small number -/
def ch : P Nat := modifyGet fun s => ((s.chr.get! s.at_).toNat - 48, { s with at_ := s.at_ + 1 })
def chars (w : Substring.Raw) : P Unit :=
  modify fun s => { s with chr := w.toString.toUTF8, at_ := 1 }
def many {α} (n : Nat) (p : P α) : P (Array α) := do
  let mut a := Array.mkEmpty n
  for _ in [0:n] do a := a.push (← p)
  return a

/-- a vector as one number -/
def packed (x y : Int) : Expr :=
  let half : Nat := 2 ^ 128
  let n := (-x).toNat + half * ((-x).toNat + (-y).toNat)
  nat (x.toNat + half * (x.toNat + y.toNat) + n + half * half * n)
def special : Array Expr := #[packed 0 (-1), packed 0 (-2), packed 0 1]
def label (p : Path) : P Expr := do
  let e ← ch
  let i ← ch
  return if e == 78 then special[i]! else p[e]!.lab[i]!
def turn : P Turn := do
  let c ← num; let s ← num; let d ← num
  let m := mkApp4 (mkConst ``V.mk) (nat c.toNat) (nat (-c).toNat) (nat s.toNat) (nat (-s).toNat)
  return ⟨c, s, mkApp2 (mkConst ``Rot.mk) m (nat d.toNat)⟩
def step (t : Turn) (k : Nat) : P Step := do
  let vs := (← get).sets[k]!
  return ⟨pair (mkConst ``Rot) tNat t.e (nat k),
    vs.map fun (x, y) => packed (t.c * x - t.s * y) (t.s * x + t.c * y)⟩

def final (w : Substring.Raw) (p : Path) : P Expr := do
  chars w
  let r ← ch
  let l ← ch
  let R ← many r (label p)
  let L ← many l (label p)
  let sup ← many (← ch) (do
    return mkApp3 cSup small[← ch]! small[← ch]! (nat (← nm)))
  let flo ← nm
  let row ← many (← ch) (do
    return mkApp6 cRow small[← ch]! small[← ch]! (nat (← nm)) small[← ch]! small[← ch]! small[← ch]!)
  let pr ← many (← ch) (do let a ← ch; let b ← ch; return nat (a + 64 * b + 4096 * (← ch)))
  let mut ex := 0
  for _ in [0:← ch] do
    let c ← ch
    let q ← many (← ch) ch
    ex := ex + (q.size + 16 * q.foldr (fun d s => d + 16 * s) 0) <<< (32 * c)
  return (mkAppN cLeaf #[lNat R.toList, lNat L.toList, lSup sup.toList, nat flo,
    lRow row.toList, lNat pr.toList, nat ex])

/-- A tree. -/
inductive N where
  | leaf (e : Expr)
  | hole
  | cmp (u v : Expr) (a b : N)
  | rot (r : Expr) (kids : Array N)
  deriving Inhabited

partial def tree (p : Path) : P N := do
  let w ← next
  match w.front with
  | 'R' =>
    let t ← turn
    let mut a := #[]
    for k in [0:(← get).sets.size] do
      a := a.push (← tree ((← step t k) :: p))
    return .rot t.e a
  | 'C' =>
    chars w
    let u ← label p
    let v ← label p
    return .cmp u v (← tree p) (← tree p)
  | 'H' => return .hole
  | _ => return .leaf (← final w p)

/-- A piece of the case tree with the choices that lead to it, last one first. -/
structure Piece where
  p : Expr
  pr : Expr
  t : N
  deriving Inhabited

def piece : P Piece := do
  let p := (← many (← num).toNat (do let t ← turn; step t (← num).toNat)).toList
  chars (← next)
  let n := ((← get).chr.size - 1) / 4
  let pr ← many n (do return pair tNat tNat (← label p) (← label p))
  return ⟨list tSel (p.map (·.sel)), list tNN pr.toList, ← tree p⟩

def tokens (s : String) : Array Substring.Raw :=
  ((s.map fun c => if c == '\n' then ' ' else c).toRawSubstring.splitOn " ").toArray

/-- A file with the pieces `a, a + 1, …`. -/
def parse (s : String) : Nat × Array Piece :=
  (do let a ← nm
      let k ← nm
      let b ← many (← nm) (do many (← nm) (do return (← num, ← num)))
      modify fun s => { s with sets := b }
      return (a, ← many k piece) : P (Nat × Array Piece)).run { tok := tokens s } |>.1

/-- Names used for one polygon. `D`, `B` and `K` are constants, `hD` and `hB` are the facts that the
proof needs. -/
structure Ctx where
  base : Name
  D : Expr := mkConst (base ++ `D)
  B : Expr := mkConst (base ++ `B)
  K : Expr := mkConst (base ++ `K)
  hD : Expr := mkConst (base ++ `D_pos)
  hB : Expr := mkConst (base ++ `B_small)

def tNone : Expr := mkApp (mkConst ``Option.none [.zero]) tSel
def tSome (r k : Expr) : Expr :=
  mkApp2 (mkConst ``Option.some [.zero]) tSel (pair (mkConst ``Rot) tNat r k)
def cons (t x l : Expr) : Expr := mkApp3 (mkConst ``List.cons [.zero]) t x l

/-- `Holds` for the choices `p` and the comparisons `q`. -/
def holds (c : Ctx) (W p q : Expr) : Expr := mkAppN (mkConst ``Holds) #[c.K, W, c.D, c.B, tNone, p, q]

partial def N.expr : N → Expr
  | .leaf e => mkApp cTree e
  | .hole => mkConst ``Tree.hole
  | .cmp u v a b => mkApp4 (mkConst ``Tree.cmp) u v a.expr b.expr
  | .rot r k => mkApp2 (mkConst ``Tree.rot) r
      (k.foldr (fun x s => mkApp2 (mkConst ``Tree.cons) x.expr s) (mkConst ``Tree.nil))

/-- The choices that lead to the holes. -/
partial def N.places (p q : Expr) : N → Array (Expr × Expr)
  | .leaf _ => #[]
  | .hole => #[(p, q)]
  | .cmp u v a b => a.places p (cons tNN (pair tNat tNat u v) q) ++
      b.places p (cons tNN (pair tNat tNat v u) q)
  | .rot r k => Id.run do
      let mut s := #[]
      for x in k, i in [0:k.size] do
        s := s ++ x.places (cons tSel (pair (mkConst ``Rot) tNat r (nat i)) p) q
      return s

/-- The tree, and the proof of `Tree.Holes`. The proofs of the holes are `h[i], h[i + 1], …`. -/
partial def N.proof (c : Ctx) (W m p q : Expr) (h : Array Expr) (i : Nat) :
    N → Expr × Expr × Nat
  | .leaf e =>
    (mkApp cTree e, mkAppN (mkConst ``Holes.leaf) #[c.K, W, c.D, c.B, m, p, q, e], i)
  | .hole => (mkConst ``Tree.hole, mkAppN (mkConst ``Holes.hole) #[c.K, W, c.D, c.B, m, p, q, h[i]!], i + 1)
  | .cmp u v a b =>
    let (a, ha, i) := a.proof c W tNone p (cons tNN (pair tNat tNat u v) q) h i
    let (b, hb, i) := b.proof c W tNone p (cons tNN (pair tNat tNat v u) q) h i
    (mkApp4 (mkConst ``Tree.cmp) u v a b,
      mkAppN (mkConst ``Holes.cmp) #[c.K, W, c.D, c.B, m, p, q, u, v, a, b, ha, hb], i)
  | .rot r k => Id.run do
    let mut i := i
    let mut s := #[]
    for x in k, j in [0:k.size] do
      let (a, ha, i') := x.proof c W tNone (cons tSel (pair (mkConst ``Rot) tNat r (nat j)) p) q h i
      s := s.push (a, ha)
      i := i'
    let mut t := mkConst ``Tree.nil
    let mut ht := mkAppN (mkConst ``Holes.nil) #[c.K, W, c.D, c.B, tSome r (nat k.size), p, q]
    for j' in [0:k.size] do
      let j := k.size - 1 - j'
      let (a, ha) := s[j]!
      ht := mkAppN (mkConst ``Holes.cons) #[c.K, W, c.D, c.B, p, q, r, nat j, a, t, ha, ht]
      t := mkApp2 (mkConst ``Tree.cons) a t
    return (mkApp2 (mkConst ``Tree.rot) r t,
      mkAppN (mkConst ``Holes.rot) #[c.K, W, c.D, c.B, m, p, q, r, t, ht], i)

def addThm (n : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .thmDecl { name := n, levelParams := [], type, value }

/-- Check piece `i` with the kernel. The theorem `case_i_holds` derives `Holds` for this piece from
`Holds` for its holes. -/
def provePiece (c : Ctx) (i : Nat) (x : Piece) : CommandElabM Unit := do
  let n := c.base ++ .mkSimple s!"case{i}"
  let holes := x.t.places x.p x.pr
  let k := holes.size
  let (t, ht, _) := x.t.proof c (.bvar k) tNone x.p x.pr ((Array.range k).map fun i => .bvar (k - 1 - i)) 0
  let d : DefinitionVal := { name := n, levelParams := [], type := mkConst ``MoserWorm.Polygon.Tree, value := t, hints := .abbrev, safety := .safe }
  liftCoreM <| addDecl <| .defnDecl d
  let bool := mkConst ``Bool
  let tru := mkConst ``Bool.true
  let ok := n.appendAfter "_ok"
  addThm ok (mkApp3 (mkConst ``Eq [.succ .zero]) bool
      (mkAppN (mkConst ``Tree.checkPart) #[c.D, c.B, mkConst n, x.p, x.pr]) tru)
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) bool tru)
  let mut type := holds c (.bvar k) x.p x.pr
  let mut value := mkAppN (mkConst ``Holds.of_check)
    #[c.K, .bvar k, c.D, c.hD, c.B, c.hB, mkConst n, x.p, x.pr, mkConst ok, ht]
  for j' in [0:k] do
    let j := k - 1 - j'
    let h := holds c (.bvar j) holes[j]!.1 holes[j]!.2
    type := .forallE `h h type .default
    value := .lam `h h value .default
  let tW := mkApp (mkConst ``UpperBound.NormalizedWitness) c.K
  addThm (n.appendAfter "_holds") (.forallE `W tW type .default) (.lam `W tW value .default)

/-- The proof for piece `i`, and the number of the next piece after it and its holes. -/
partial def build (c : Ctx) (W : Expr) (i : Nat) : CommandElabM (Expr × Nat) := do
  let n := c.base ++ .mkSimple s!"case{i}_holds"
  let k := (← getConstInfo n).type.getForallBinderNames.length - 1
  let mut e := mkApp (mkConst n) W
  let mut i := i + 1
  for _ in [0:k] do
    let (h, i') ← build c W i
    e := mkApp e h
    i := i'
  return (e, i)

/-- `check_cases base "file"` checks the pieces in a file. -/
elab "check_cases " base:ident file:str : command => do
  let (a, ps) := parse (← IO.FS.readFile file.getString)
  let mut i := a
  for x in ps do
    provePiece { base := `MoserWorm.Polygon ++ base.getId } i x
    i := i + 1

/-- `assemble_cases base` proves `base.holds` from all pieces. -/
elab "assemble_cases " base:ident : command => do
  let c : Ctx := { base := `MoserWorm.Polygon ++ base.getId }
  let (e, _) ← build c (.bvar 0) 0
  let tW := mkApp (mkConst ``UpperBound.NormalizedWitness) c.K
  addThm (c.base ++ `holds) (.forallE `W tW (holds c (.bvar 0) (list tSel []) (list tNN [])) .default)
    (.lam `W tW e .default)

end MoserWorm.Polygon.Load

end
