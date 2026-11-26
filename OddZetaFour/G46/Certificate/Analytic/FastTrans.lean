import OddZetaFour.G46.Certificate.Analytic.Bounds

namespace OddZetaFour.G46.Certificate.Analytic

/-- The kernel reads a six-bit index through a balanced tree of rounded entries. -/
inductive SmallTable where
  | leaf (a : Bounds)
  | node (even odd : SmallTable)

def SmallTable.lookup : SmallTable → Nat → Bounds
  | .leaf a, _ => a
  | .node a b, k => if k % 2 = 0 then a.lookup (k/2) else b.lookup (k/2)

def SmallTable.check (spec : Nat → Bounds) : SmallTable → Nat → Nat → Nat → Bool
  | .leaf a, 0, i, _ => let b := spec i; decide (a.lo ≤ b.lo ∧ b.hi ≤ a.hi)
  | .node a b, d+1, i, step =>
    a.check spec d i (step*2) && b.check spec d (i+step) (step*2)
  | _, _, _, _ => false

structure FastTrans where
  logTable : SmallTable
  atanTable : SmallTable
  lnTwo : Bounds
  pi : Bounds

def FastTrans.check (t : FastTrans) : Bool :=
  let b := Bounds.lnTwo
  let p := Bounds.piBounds
  decide (t.lnTwo.lo ≤ b.lo ∧ b.hi ≤ t.lnTwo.hi ∧ t.pi.lo ≤ p.lo ∧ p.hi ≤ t.pi.hi) &&
  t.logTable.check (fun i => Bounds.logPoint b ((64+(i : Int))*unit/64)) 6 0 1 &&
  t.atanTable.check (fun i => Bounds.atanPoint p ((i : Int)*unit/64)) 6 0 1

private theorem unitBinaryExponent : Nat.log2 unit.toNat = 66 := by decide

private def logAnchor (t : FastTrans) (x : Int) : Bounds × Int × Int :=
  let e0 : Int := (Nat.log2 x.toNat : Int) - 66
  let s0 : Int := 2^e0.natAbs
  let smaller := if e0 < 0 then x*s0 < unit else x < unit*s0
  let e := if smaller then e0-1 else e0
  let s : Int := 2^e.natAbs
  let (n,d) := if e < 0 then (x*s,unit) else (x,unit*s)
  let j := (64*n/d-64).toNat
  let base := (64+(j : Int))*d
  (t.lnTwo.scale e + t.logTable.lookup j, 64*n-base, base)

private def logRemainderUpper (r : Int) : Int :=
  let a := ceilDiv unit 7
  let b := ceilDiv (a*r) unit+ceilDiv (-unit) 6
  let c := ceilDiv (b*r) unit+ceilDiv unit 5
  let d := ceilDiv (c*r) unit+ceilDiv (-unit) 4
  let e := ceilDiv (d*r) unit+ceilDiv unit 3
  let f := ceilDiv (e*r) unit+ceilDiv (-unit) 2
  let g := ceilDiv (f*r) unit+unit
  ceilDiv (g*r) unit

private def logRemainderLower (r : Int) : Int :=
  let a := -unit/6
  let b := a*r/unit+unit/5
  let c := b*r/unit+(-unit)/4
  let d := c*r/unit+unit/3
  let e := d*r/unit+(-unit)/2
  let f := e*r/unit+unit
  f*r/unit

def FastTrans.logUpperPoint (t : FastTrans) (x : Int) : Int :=
  if x = unit then 0 else
    let (base,n,d) := logAnchor t x
    base.hi + logRemainderUpper (ceilDiv (n*unit) d)

def FastTrans.logPoint (t : FastTrans) (x : Int) : Bounds :=
  if x = unit then Bounds.point 0 else
    let (base,n,d) := logAnchor t x
    ⟨base.lo+logRemainderLower (n*unit/d),
     base.hi+logRemainderUpper (ceilDiv (n*unit) d)⟩

def FastTrans.log (t : FastTrans) (x : Bounds) : Bounds :=
  let l := t.logPoint x.lo
  if x.lo = x.hi then l else ⟨l.lo,(t.logPoint x.hi).hi⟩

private def atanUnit (t : FastTrans) (x : Int) : Bounds :=
  let j := min 63 ((64*x/unit).toNat)
  let j' : Int := j
  let rem := Bounds.ofRatio (64*x-j'*unit) (64*unit+j'*x)
  let sq := rem.square
  let cube := sq*rem
  let fifth := sq*cube
  let seventh := sq*fifth
  let anchor := t.atanTable.lookup j
  ⟨anchor.lo+rem.lo-ceilDiv cube.hi 3+fifth.lo/5-ceilDiv seventh.hi 7,
   anchor.hi+rem.hi-cube.lo/3+ceilDiv fifth.hi 5⟩

private def atanNonneg (t : FastTrans) (x : Int) : Bounds :=
  if x ≤ unit then atanUnit t x else
    let u := Bounds.ofRatio unit x
    t.pi.divInt 2 - ⟨(atanUnit t u.lo).lo,(atanUnit t u.hi).hi⟩

def FastTrans.atanPoint (t : FastTrans) (x : Int) : Bounds :=
  if x < 0 then -(atanNonneg t (-x)) else atanNonneg t x

def FastTrans.atan (t : FastTrans) (x : Bounds) : Bounds :=
  let l := t.atanPoint x.lo
  if x.lo = x.hi then l else ⟨l.lo,(t.atanPoint x.hi).hi⟩

end OddZetaFour.G46.Certificate.Analytic
