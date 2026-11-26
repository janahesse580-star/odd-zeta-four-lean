import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Defs

namespace OddZetaFour.G46.Certificate.Analytic

/-- Unit of the outward-rounded fixed-point intervals used by the certificate. -/
def unit : Int := 10 ^ 20

def ceilDiv (a b : Int) : Int := -((-a) / b)

structure Bounds where
  lo : Int
  hi : Int
  deriving Inhabited, Repr

namespace Bounds

def point (x : Int) : Bounds := ⟨x, x⟩
def ofInt (x : Int) : Bounds := point (x * unit)
def ofRatio (a b : Int) : Bounds := ⟨a * unit / b, ceilDiv (a * unit) b⟩
def ofRat (x : ℚ) : Bounds := ofRatio x.num x.den

def add (a b : Bounds) : Bounds := ⟨a.lo + b.lo, a.hi + b.hi⟩
def neg (a : Bounds) : Bounds := ⟨-a.hi, -a.lo⟩
def sub (a b : Bounds) : Bounds := a.add b.neg

def scale (a : Bounds) (k : Int) : Bounds :=
  if k < 0 then ⟨a.hi * k, a.lo * k⟩ else ⟨a.lo * k, a.hi * k⟩

def mul (a b : Bounds) : Bounds :=
  let ac := a.lo * b.lo
  let ad := a.lo * b.hi
  let bc := a.hi * b.lo
  let bd := a.hi * b.hi
  ⟨min (min ac ad) (min bc bd) / unit, ceilDiv (max (max ac ad) (max bc bd)) unit⟩

def divInt (a : Bounds) (d : Int) : Bounds :=
  ⟨a.lo / d, ceilDiv a.hi d⟩

/-- Division for a denominator interval with positive lower endpoint. -/
def divPositive (a b : Bounds) : Bounds :=
  let al := a.lo * unit
  let ah := a.hi * unit
  ⟨min (al / b.lo) (al / b.hi), max (ceilDiv ah b.lo) (ceilDiv ah b.hi)⟩

def square (a : Bounds) : Bounds :=
  let ll := a.lo * a.lo
  let hh := a.hi * a.hi
  let l := if a.lo ≤ 0 ∧ 0 ≤ a.hi then 0 else min ll hh
  ⟨l / unit, ceilDiv (max ll hh) unit⟩

def sqrt (a : Bounds) : Bounds :=
  let l : Int := Nat.sqrt ((a.lo * unit).toNat)
  let h : Int := Nat.sqrt ((a.hi * unit).toNat)
  ⟨l, if h*h = a.hi * unit then h else h+1⟩

def hull (a b : Bounds) : Bounds := ⟨min a.lo b.lo, max a.hi b.hi⟩
def maxWith (a b : Bounds) : Bounds := ⟨max a.lo b.lo, max a.hi b.hi⟩

instance : Add Bounds := ⟨add⟩
instance : Neg Bounds := ⟨neg⟩
instance : Sub Bounds := ⟨sub⟩
instance : Mul Bounds := ⟨mul⟩

private def one : Bounds := ofInt 1
private def zero : Bounds := point 0

/-- Twice the inverse-hyperbolic-tangent series for 0 ≤ z ≤ 1/3.
The omitted positive tail is less than one unit at this precision. -/
private def atanhLog (z : Bounds) : Bounds :=
  let z2 := z.square
  let (_, sum) := (List.range 22).foldl (fun (t, s) k =>
    (t * z2, s + (t.scale 2).divInt (2 * (k : Int) + 1))) (z, zero)
  ⟨sum.lo, sum.hi + 1⟩

def lnTwo : Bounds := atanhLog (ofRatio 1 3)

/-- Logarithm of x / unit, for positive x. Exact range reduction puts the
logarithm argument in [1,2). -/
def logPoint (ln2 : Bounds) (x : Int) : Bounds :=
  if x = unit then zero else
    let initial : Int := (Nat.log2 x.toNat : Int) - Nat.log2 unit.toNat
    let power : Int := 2 ^ initial.natAbs
    let smaller := if initial < 0 then x * power < unit else x < unit * power
    let e := if smaller then initial - 1 else initial
    let power : Int := 2 ^ e.natAbs
    let (n, d) := if e < 0 then (x * power, unit) else (x, unit * power)
    ln2.scale e + atanhLog (ofRatio (n-d) (n+d))

def ln (x ln2 : Bounds) : Bounds :=
  let l := logPoint ln2 x.lo
  if x.lo = x.hi then l else ⟨l.lo, (logPoint ln2 x.hi).hi⟩

/-- Alternating arctangent series on [-1/2,1/2], allowing one unit
of range-reduction rounding at either endpoint. -/
private def atanSmall (x : Bounds) : Bounds :=
  let x2 := x.square
  let (_, sum) := (List.range 36).foldl (fun (t, s) k =>
    let a := t.divInt (2 * (k : Int) + 1)
    (t * x2, if k % 2 = 0 then s + a else s - a)) (x, zero)
  ⟨sum.lo - 1, sum.hi + 1⟩

def piBounds : Bounds := (atanSmall (ofRatio 1 5)).scale 16 - (atanSmall (ofRatio 1 239)).scale 4

private def atanUnit (pi : Bounds) (x : Bounds) : Bounds :=
  if unit / 2 < x.lo then pi.divInt 4 + atanSmall ((x-one).divPositive (x+one))
  else atanSmall x

private def atanNonneg (pi : Bounds) (q : Int) : Bounds :=
  if unit < q then pi.divInt 2 - atanUnit pi (ofRatio unit q)
  else atanUnit pi (point q)

def atanPoint (pi : Bounds) (q : Int) : Bounds :=
  if q < 0 then -(atanNonneg pi (-q)) else atanNonneg pi q

def atan (x pi : Bounds) : Bounds :=
  let l := atanPoint pi x.lo
  if x.lo = x.hi then l else ⟨l.lo, (atanPoint pi x.hi).hi⟩

end Bounds
end OddZetaFour.G46.Certificate.Analytic
