import OddZetaFour.G46.Certificate.Analytic.FastTrans
import OddZetaFour.G46.Certificate.Analytic.Geometry

namespace OddZetaFour.G46.Certificate.Analytic

def curveUnit : Int := 46*4096*10^9
def circleUnit : Int := 10^9
def circleMassUnit : Int := 9999999998

structure IntPoint where
  x : Int
  y : Int
  deriving DecidableEq, Inhabited, Repr

structure FastCircle where
  x : Int
  y : Int
  radius : Int
  mass : Int
  deriving Inhabited, Repr

def IntPoint.matches (p : IntPoint) (q : Point) : Bool :=
  (p.x*q.x.den == curveUnit*q.x.num) && (p.y*q.y.den == curveUnit*q.y.num)

def FastCircle.matches (p : FastCircle) (q : Circle) : Bool :=
  (p.x*q.x.den == circleUnit*q.x.num) && (p.y*q.y.den == circleUnit*q.y.num) &&
  (p.radius*q.radius.den == circleUnit*q.radius.num) &&
  (p.mass*q.mass.den == circleMassUnit*q.mass.num) &&
  decide (0 < p.radius ∧ 0 < p.mass)

def FastCircle.reflected (c : FastCircle) : FastCircle := { c with y := -c.y }

def checkIntegerKnots (raw : List Point) (fixed : List IntPoint) : Bool :=
  decide (raw.length = fixed.length) && (raw.zip fixed).all (fun (q,p) => p.matches q)

def checkIntegerCircles (raw : List Circle) (fixed : List FastCircle) : Bool :=
  decide (raw.length = fixed.length) && (raw.zip fixed).all (fun (q,p) => p.matches q)

def checkDyadicPoint (p a b : IntPoint) (num den : Int) : Bool :=
  decide (0 < den ∧ 0 ≤ num ∧ num ≤ den ∧
    p.x * den = a.x * (den-num) + b.x * num ∧ p.y * den = a.y * (den-num) + b.y * num)

private def circleShift : Int := curveUnit^2/circleUnit
private def scaleSq : Int := curveUnit^2
private def scale4 : Int := curveUnit^4

private def phaseEnds : List (Int × Int) :=
  let zeros : List (Int × Int) := [(0,10),(-1,10),(-2,10),(-3,11),(-4,12)]
  let poles : List (Int × Int) := [(0,4),(2,1),(3,1),(4,1),(5,1),(6,1),(7,1)]
  let ends (a b m : Int) := [(a-41,-m),(b-41,m)]
  let zeroEnds := zeros.flatMap (fun (l,r) => ends l r 1 ++ ends (82-r) (82-l) 1)
  (zeroEnds ++ poles.flatMap (fun (d,m) => ends (18+d) (64-d) (-m))).map
    (fun (a,m) => (a*(curveUnit/46),m))

private def phasePrimitive (t : FastTrans) (x y : Int) : Bounds :=
  let u := Bounds.ofRatio x curveUnit
  if x = 0 ∧ y = 0 then Bounds.point 0 else
  let l := t.log (Bounds.ofRatio (x*x+y*y) scaleSq)
  let base := u*((l.divInt 2)-Bounds.ofInt 1)
  if y = 0 then base else
    base + (Bounds.ofRatio y curveUnit)*(t.atan (Bounds.ofRatio x y))

def fastPhaseEndpoint (t : FastTrans) (p : IntPoint) : Int :=
  let phase := phaseEnds.foldl (fun total (e,m) =>
    total + (phasePrimitive t (p.x+e) p.y).scale m)
    (t.pi*(Bounds.ofRatio (-2*p.y) curveUnit))
  phase.hi

private def circleLogUpper (t : FastTrans) (re im : Int) (c : FastCircle) : Int :=
  let a := re-c.x*circleShift
  let b := im-c.y*circleShift
  let d := max (a*a+b*b) ((c.radius*circleShift)^2)
  t.logUpperPoint (ceilDiv (d*unit) scale4)

def fastCircleEndpoint (t : FastTrans) (cs : List FastCircle) (p : IntPoint) : Int :=
  let re := p.x*p.x-p.y*p.y
  let im := 2*p.x*p.y
  let sum := cs.foldl (fun total c =>
    total+c.mass*(circleLogUpper t re im c+circleLogUpper t re im c.reflected)) 0
  ceilDiv (70*sum) (92*circleMassUnit)

def fastEndpoint (t : FastTrans) (cs : List FastCircle) (p : IntPoint) : Int :=
  fastPhaseEndpoint t p + fastCircleEndpoint t cs p

private def phaseCurvature (p q v : IntPoint) (sign : Int) : Option Int :=
  let speed := v.x*v.x+v.y*v.y
  let absP := p.x*p.x+p.y*p.y
  let absQ := q.x*q.x+q.y*q.y
  let dot := -(p.x*v.x+p.y*v.y)
  let cross := p.x*v.y-p.y*v.x
  let lower := if dot ≤ 0 then absP else if speed ≤ dot then absQ else cross*cross/speed
  if lower ≤ 0 then none else
  let upper := max absP absQ
  let rr := v.x*v.x-v.y*v.y
  let ii := 2*v.x*v.y
  let numerator := min (sign*(rr*p.x+ii*p.y)) (sign*(rr*q.x+ii*q.y))
  some (unit*numerator/(curveUnit*(if numerator < 0 then lower else upper)))

def fastPhaseSecond (p q : IntPoint) : Option Int :=
  let v : IntPoint := ⟨q.x-p.x,q.y-p.y⟩
  phaseEnds.foldlM (fun total (e,m) => do
    return total + (← phaseCurvature ⟨p.x+e,p.y⟩ ⟨q.x+e,q.y⟩ v m)) 0

structure Quadratic where
  a : Int
  b : Int
  c : Int

structure Quartic where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int

private def quarticSumSq (x y : Quadratic) : Quartic :=
  ⟨x.a*x.a+y.a*y.a,
   2*(x.a*x.b+y.a*y.b),
   x.b*x.b+y.b*y.b+2*(x.a*x.c+y.a*y.c),
   2*(x.b*x.c+y.b*y.c),
   x.c*x.c+y.c*y.c⟩

private def quarticRange12 (g : Quartic) : Int × Int :=
  let a := 12*g.a
  let b := a+3*g.b
  let c := a+6*g.b+2*g.c
  let d := a+9*g.b+6*g.c+3*g.d
  let e := a+12*(g.b+g.c+g.d+g.e)
  (min a (min b (min c (min d e))), max a (max b (max c (max d e))))

private def derivativeAbs12 (g : Quartic) : Int :=
  let a := 12*g.b
  let b := a+8*g.c
  let c := a+16*g.c+12*g.d
  let d := a+24*g.c+36*g.d+48*g.e
  max (a.natAbs : Int) (max (b.natAbs : Int) (max (c.natAbs : Int) (d.natAbs : Int)))

private def secondLower12 (g : Quartic) : Int :=
  let a := 24*g.c
  let b := a+36*g.d
  let c := a+72*g.d+144*g.e
  min a (min b c)

private def logNumerLower60 (g : Quartic) : Int :=
  let a := 2*g.c*g.a-g.b*g.b
  let b := 6*g.d*g.a-2*g.b*g.c
  let c := 12*g.e*g.a-2*g.c*g.c
  let d := 4*g.b*g.e-4*g.c*g.d
  let e := -2*g.c*g.e-3*g.d*g.d
  let f := -6*g.d*g.e
  let h := -4*g.e*g.e
  let b0 := 60*a
  let b1 := b0+10*b
  let b2 := b0+20*b+4*c
  let b3 := b0+30*b+12*c+3*d
  let b4 := b0+40*b+24*c+12*d+4*e
  let b5 := b0+50*b+40*c+30*d+20*e+10*f
  let b6 := b0+60*(b+c+d+e+f+h)
  min b0 (min b1 (min b2 (min b3 (min b4 (min b5 b6)))))

private def circleCurvature (a b : Quadratic) (c : FastCircle) : Int :=
  let g := quarticSumSq {a with a := a.a-c.x*circleShift}
    {b with a := b.a-c.y*circleShift}
  let (lower,upper) := quarticRange12 g
  let radius := 12*(c.radius*circleShift)^2
  if upper ≤ radius then 0 else
    let den := max lower radius
    let dd := secondLower12 g
    let dp := derivativeAbs12 g
    let first := unit*dd/(if dd < 0 then den else upper) - ceilDiv (unit*dp^2) (den*den)
    let both := if first < 0 ∧ lower ≤ 3*radius then
      let numer := logNumerLower60 g
      let s := if numer < 0 then den else upper
      max first (unit*numer*144/(60*s*s))
      else first
    if lower ≤ radius then min 0 both else both

def fastCircleSecond (cs : List FastCircle) (p q : IntPoint) : Int :=
  let dx := q.x-p.x
  let dy := q.y-p.y
  let a := Quadratic.mk (p.x*p.x-p.y*p.y) (2*(p.x*dx-p.y*dy)) (dx*dx-dy*dy)
  let b := Quadratic.mk (2*p.x*p.y) (2*(p.x*dy+p.y*dx)) (2*dx*dy)
  let total := cs.foldl (fun total c =>
    total + c.mass*(circleCurvature a b c+circleCurvature a b c.reflected)) 0
  70*total/(92*circleMassUnit)

def fastSecond (cs : List FastCircle) (p q : IntPoint) : Option Int :=
  (fastPhaseSecond p q).map (fun phase => phase + fastCircleSecond cs p q)

def checkSecond (cs : List FastCircle) (p q : IntPoint) (lower : Int) : Bool :=
  decide (p.y < q.y) &&
  (fastSecond cs p q).any (fun second => decide (lower ≤ second))

def checkEndpointUpper (t : FastTrans) (cs : List FastCircle) (p : IntPoint) (upper : Int) : Bool :=
  decide (0 ≤ p.y) &&
  phaseEnds.all (fun (e,_) =>
    let d := (p.x+e)^2+p.y^2
    decide (d = 0 ∨ scaleSq ≤ d*unit)) &&
  decide (fastEndpoint t cs p ≤ upper)

def checkBoundedPanel (leftUpper rightUpper lower cap : Int) : Bool :=
  decide (chordUpper leftUpper rightUpper lower ≤ cap)

end OddZetaFour.G46.Certificate.Analytic
