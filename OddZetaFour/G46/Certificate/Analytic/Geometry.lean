import OddZetaFour.G46.Certificate.Analytic.Bounds
import Mathlib.Data.Nat.Choose.Basic

namespace OddZetaFour.G46.Certificate.Analytic

structure Point where
  x : ℚ
  y : ℚ
  deriving Inhabited, Repr

structure Circle where
  x : ℚ
  y : ℚ
  radius : ℚ
  mass : ℚ
  deriving Inhabited, Repr

structure Panel where
  edge : Nat
  left : ℚ
  right : ℚ
  deriving Inhabited, Repr

structure Block where
  left : ℚ
  right : ℚ
  weight : Int

def phaseBlocks : List Block :=
  let zeros : List (Int × Int) := [(0,10),(-1,10),(-2,10),(-3,11),(-4,12)]
  let poles : List (Int × Int) := [(0,4),(2,1),(3,1),(4,1),(5,1),(6,1),(7,1)]
  let block (a b weight : Int) : Block := ⟨((a-41 : Int) : ℚ)/46, ((b-41 : Int) : ℚ)/46, weight⟩
  (zeros.flatMap fun (l,r) => [block l r 1, block (82-r) (82-l) 1]) ++
    (poles.map fun (d,m) => block (18+d) (64-d) (-m))

def rho : Bounds := Bounds.ofRatio 70 46
def twiceRho : Bounds := Bounds.ofRatio 140 46

def lerp (p q : Point) (t : ℚ) : Point := ⟨p.x+t*(q.x-p.x), p.y+t*(q.y-p.y)⟩

structure WeightedCircle where
  x : Bounds
  y : Bounds
  radiusSq : Bounds
  weight : Bounds

def reflectedCircles (cs : List Circle) : List WeightedCircle :=
  cs.flatMap fun circle =>
    let x := Bounds.ofRat circle.x
    let y := Bounds.ofRat circle.y
    let r := (Bounds.ofRat circle.radius).square
    let w := Bounds.ofRat (70 * circle.mass / 92)
    [⟨x,y,r,w⟩, ⟨x,-y,r,w⟩]

private def zero : Bounds := Bounds.point 0
private def one : Bounds := Bounds.ofInt 1

private def primitive (ln2 pi : Bounds) (q : Point) : Bounds :=
  let x := Bounds.ofRat q.x
  if q.y.num = 0 then
    if q.x.num = 0 then zero
    else x * ((if q.x.num < 0 then -x else x).ln ln2 - one)
  else
    let y := Bounds.ofRat q.y
    x * (((x.square + y.square).ln ln2).divInt 2 - one) + y * (x.divPositive y).atan pi

def phaseEndpoint (ln2 pi : Bounds) (p : Point) : Int :=
  let y := Bounds.ofRat p.y
  (phaseBlocks.foldl (fun s b =>
    s + (primitive ln2 pi ⟨p.x+b.right, p.y⟩ - primitive ln2 pi ⟨p.x+b.left, p.y⟩).scale b.weight)
    ((pi*y).scale (-2))).hi

def circleEndpoint (ln2 : Bounds) (cs : List WeightedCircle) (p : Point) : Int :=
  let x := Bounds.ofRat p.x
  let y := Bounds.ofRat p.y
  let re := x.square-y.square
  let im := (x*y).scale 2
  let sum := cs.foldl (fun s c =>
    let d := (re-c.x).square + (im-c.y).square
    s + c.weight * (d.maxWith c.radiusSq).ln ln2) zero
  sum.hi

def endpoint (ln2 pi : Bounds) (cs : List WeightedCircle) (p : Point) : Int :=
  phaseEndpoint ln2 pi p + circleEndpoint ln2 cs p

private def polyAdd : List Bounds → List Bounds → List Bounds
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a+b) :: polyAdd as bs

private def polyMul : List Bounds → List Bounds → List Bounds
  | [], _ => []
  | a :: as, bs => polyAdd (bs.map (fun b => a*b)) (zero :: polyMul as bs)

private def polySub (a b : List Bounds) : List Bounds := polyAdd a (b.map Neg.neg)

private def derivative (a : List Bounds) : List Bounds :=
  a.tail.zipIdx.map fun (c,j) => c.scale ((j : Int)+1)

private def bernstein (a : List Bounds) : Bounds :=
  let n := a.length - 1
  let coeffs := (List.range (n+1)).map fun k =>
    (a.take (k+1)).zipIdx.foldl (fun s (x,i) =>
      s + x * Bounds.ofRatio (k.choose i) (n.choose i)) zero
  (coeffs.drop 1).foldl Bounds.hull (coeffs.headD zero)

private def phasePart (p q v : Point) (sign : Int) : Option Int := do
  let rr := Bounds.ofRat (v.x*v.x - v.y*v.y)
  let ii := Bounds.ofRat (2*v.x*v.y)
  let scaled (z : Point) := (rr * Bounds.ofRat z.x + ii * Bounds.ofRat z.y).scale sign
  let numer := (scaled p).hull (scaled q)
  let speedSq := v.x*v.x+v.y*v.y
  if speedSq.num = 0 then none else
  let t := min 1 (max 0 (-(p.x*v.x+p.y*v.y)/speedSq))
  let closest := lerp p q t
  let absSq (z : Point) := z.x*z.x + z.y*z.y
  let denom := (Bounds.ofRat (absSq closest)).hull (Bounds.ofRat (max (absSq p) (absSq q)))
  if denom.lo ≤ 0 then none else some (numer.divPositive denom).lo

private def circleCurvature (a b : List Bounds) (c : WeightedCircle) : Option Int := do
  let aa := (a.headD zero - c.x) :: a.tail
  let bb := (b.headD zero - c.y) :: b.tail
  let g := polyAdd (polyMul aa aa) (polyMul bb bb)
  let bounds := bernstein g
  if bounds.hi ≤ c.radiusSq.lo then some 0 else
    let den : Bounds := ⟨max bounds.lo c.radiusSq.lo, bounds.hi⟩
    if den.square.lo ≤ 0 then none else
    let gd := derivative g
    let gdd := derivative gd
    let first := ((bernstein gdd).divPositive den - (bernstein gd).square.divPositive den.square).lo
    let both := if first < 0 ∧ bounds.lo ≤ 3*c.radiusSq.hi then
      let numer := bernstein (polySub (polyMul gdd g) (polyMul gd gd))
      max first (numer.divPositive den.square).lo
      else first
    let low := if bounds.lo ≤ c.radiusSq.hi then min 0 both else both
    some (c.weight * Bounds.point low).lo

def phaseSecond (p q : Point) : Option Int := do
  let v : Point := ⟨q.x-p.x,q.y-p.y⟩
  phaseBlocks.foldlM (fun sum block => do
    let a ← phasePart ⟨p.x+block.left,p.y⟩ ⟨q.x+block.left,q.y⟩ v (-block.weight)
    let b ← phasePart ⟨p.x+block.right,p.y⟩ ⟨q.x+block.right,q.y⟩ v block.weight
    return sum + a + b) 0

def circleSecond (cs : List WeightedCircle) (p q : Point) : Option Int := do
  let v : Point := ⟨q.x-p.x,q.y-p.y⟩
  let x := Bounds.ofRat p.x
  let y := Bounds.ofRat p.y
  let dx := Bounds.ofRat v.x
  let dy := Bounds.ofRat v.y
  let a := [x.square-y.square, (x*dx-y*dy).scale 2, dx.square-dy.square]
  let b := [(x*y).scale 2, (x*dy+y*dx).scale 2, (dx*dy).scale 2]
  cs.foldlM (fun sum c => do return sum + (← circleCurvature a b c)) 0

/-- Lower bound on the second derivative in the unit interval panel coordinate. -/
def lowerSecond (cs : List WeightedCircle) (p q : Point) : Option Int := do
  return (← phaseSecond p q) + (← circleSecond cs p q)

def chordUpper (a b lower : Int) : Int :=
  let m := max 0 (-lower)
  if m = 0 ∨ 2*((a-b).natAbs : Int) ≥ m then max a b
  else a + ceilDiv ((m+2*(b-a))^2) (8*m)

def tailUpper (pi : Bounds) (cs : List WeightedCircle) (p : Point) : Option Int :=
  let x := Bounds.ofRat p.x
  let y := Bounds.ofRat p.y
  let absSq := x.square+y.square
  let largest := cs.foldl (fun m c => max m ((c.x.square+c.y.square).sqrt.hi)) 0
  if y.lo ≤ 0 ∨ absSq.lo ≤ largest then none else
    let lengths := phaseBlocks.foldl (fun s b =>
      if b.weight > 0 then s + ((b.weight : ℚ) * (b.right-b.left)) else s) 0
    let v := pi.scale (-2) + (Bounds.ofRat lengths).divPositive y +
      (((rho * absSq.sqrt).scale 4).divPositive (absSq - Bounds.point largest))
    some v.hi

end OddZetaFour.G46.Certificate.Analytic
