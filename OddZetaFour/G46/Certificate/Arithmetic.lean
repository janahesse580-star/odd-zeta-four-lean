import Init

namespace OddZetaFour.G46.Certificate

/-- Rational endpoint encoded by natural numbers. All evaluation below uses integer arithmetic. -/
structure Endpt where
  num : Nat
  den : Nat
  deriving Repr

def radii : List (Int × Int) := [(16,1),(17,1),(18,1),(19,1),(20,1),(21,1),(23,4)]
def zeroBands : List (Int × Int) := [(31,41),(31,42),(31,43),(30,44),(29,45)]
def endpoints : List Int := [16,17,18,19,20,21,23,29,30,31,41,42,43,44,45]

def hits (lo hi t period : Int) : Int :=
  (hi - t) / period - (lo - t) / period

private def insertIntWall (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys
    else if x == y then y :: ys else y :: insertIntWall x ys

def segments (points : List Int) : List (Int × Int) :=
  let walls := points.foldl (fun s x => insertIntWall x s) []
  walls.zip (walls.drop 1)
def countZeros (t p D : Int) : Int :=
  zeroBands.foldl (fun v (a,b) =>
    v + hits (-b*D) (-a*D) t p + hits (a*D) (b*D) t p) 0

def multiplicity (t D : Int) : Int :=
  radii.foldl (fun v (r,m) => if t < r*D then v+m else v) 0

def evalZeros (t D : Int) : Int :=
  zeroBands.foldl (fun v (a,b) => if a*D < t && t < b*D then v+1 else v) 0

def widthParts (a b : Endpt) : Nat × Nat :=
  (b.num * a.den - a.num * b.den, a.den * b.den)

def validInterval (a b : Endpt) : Bool :=
  a.den != 0 && b.den != 0 && a.num*b.den < b.num*a.den

def midpointParts (a b : Endpt) : Int × Int :=
  ((4*(a.num*b.den + b.num*a.den) : Nat), (8*a.den*b.den : Nat))

structure SmallRow where
  a : Endpt
  b : Endpt
  upperUnits : Nat
  hurwitz : List (Nat × Nat)
  deriving Repr

/-- Coefficients of the symmetric floor count at the indicated positive endpoints.
Poles contribute their multiplicity. Each zero interval contributes its lower
endpoint with weight one and its upper endpoint with weight minus one. -/
private def smallEndpoints : List (Nat × Int) :=
  [(16,1),(17,1),(18,1),(19,1),(20,1),(21,1),(23,4),
    (29,1),(30,1),(31,3),(41,-1),(42,-1),(43,-1),(44,-1),(45,-1)]

private def insertSmallEvent (x : Nat) (d : Int) : List (Nat × Int) → List (Nat × Int)
  | [] => [(x,d)]
  | (y,e) :: rest =>
    if x < y then (x,d) :: (y,e) :: rest
    else if x == y then (y,e+d) :: rest
    else (y,e) :: insertSmallEvent x d rest

private def sweepSmall (prev : Nat) (height : Int) (f g : Nat) :
    List (Nat × Int) → Nat × Nat
  | [] => (f,g)
  | (wall,delta) :: rest =>
    let width := wall-prev
    let v := height.toNat
    sweepSmall wall (height+delta) (f+width*v) (g+width*((v-1)*(v-1)/4)) rest

/-- Put w = qD + r. In an open room the symmetric floor count is
2q + [t < r] + [D-r < t]. Sweep its two changes at r and D-r.
Coincident wall events are added, and every distinct wall remains in the sweep. -/
def smallScores (m D : Nat) : Nat × Nat :=
  let poleBase := radii.foldl (fun s (r,k) => s+k.toNat*(2*r.toNat*m/D)) 0
  let zeroBase := zeroBands.foldl (fun s (a,b) => s+2*((b-a).toNat*m/D)) 0
  let (height,walls) := smallEndpoints.foldl (fun (s,events) (edge,coefficient) =>
    let w := edge*m
    let q := w/D
    let r := w%D
    let base := s+coefficient*(2*(q : Int))
    if r == 0 then (base,events)
    else (base+coefficient,insertSmallEvent (D-r) coefficient (insertSmallEvent r (-coefficient) events)))
    ((4 : Int)+(zeroBase : Int)-(poleBase : Int),[(D,0)])
  sweepSmall 0 height 0 0 walls

private def hurwitzWitness (d top2 top3 tail2 tail3 : Nat) :
    Nat → Nat → Nat → Nat → List (Nat × Nat) → Option (Nat × Nat)
  | 0, x, sum2, sum3, [(u,v)] =>
    let last := x-d
    if tail2 ≤ u*last && tail3 ≤ v*(2*last*last) then
      some (sum2+u,sum3+v)
    else none
  | k+1, x, sum2, sum3, (u,v) :: rest =>
    let square := x*x
    if top2 ≤ u*square && top3 ≤ v*(square*x) then
      hurwitzWitness d top2 top3 tail2 tail3 k (x+d) (sum2+u) (sum3+v) rest
    else none
  | _, _, _, _, _ => none

/-- Checks 20 summand bounds and the integral remainder by integer
multiplication. Every generated quotient is an untrusted upper witness. -/
def checkSmallRow (r : SmallRow) : Bool :=
  let (m,D) := midpointParts r.a r.b
  let (f,g) := smallScores m.toNat D.toNat
  let (u,v) := widthParts r.a r.b
  let d := r.a.den
  let q := r.a.num + (if 11*r.a.num < 9*d then 2 else 1)*d
  let tail2 := 10^26*d
  let tail3 := tail2*d
  validInterval r.a r.b && r.b.num ≤ r.b.den &&
    match hurwitzWitness d tail3 (tail3*d) tail2 tail3 20 q 0 0 r.hurwitz with
    | none => false
    | some (h2,h3) =>
      10^18*u*(140*f*h2+(f+g)*h3) ≤
        r.upperUnits*v*46*D.toNat*140*10^26

structure HighRow where
  a : Endpt
  b : Endpt
  upperNum : Nat
  upperDen : Nat
  deriving Repr

def criticalHighSegments (p D : Int) : List (Int × Int) :=
  let lo := p-31*D
  let hi := 23*D
  let internal := (radii.map Prod.fst).map (· * D) ++
    zeroBands.flatMap (fun (a,b) => ([a,-a,b,-b] : List Int).flatMap (fun x =>
      ([-2,-1,0,1,2] : List Int).map (fun k => x*D+k*p)))
  segments (lo :: hi :: internal.filter (fun x => lo < x && x < hi))

def highHeight (p D j : Int) (strips : List (Int × Int)) : Int :=
  strips.foldl (fun v (l,u) =>
    let t := (l+u)/2
    let m := multiplicity t D
    let d := max 0 (5-evalZeros (p-t) D)
    v+(u-l)*max 0 (min (min m d) (1+(m+4-countZeros t p D-j)/2))) 0

def combineFraction (a b : Nat × Nat) : Nat × Nat :=
  (a.1*b.2+b.1*a.2,a.2*b.2)

def highLayer (u v D : Int) : Nat × Nat :=
  let left := 3*u-v
  let right := 3*v-u
  let low := min left right
  let high := max left right
  let top := 140*D
  if low < top && top < high then
    let delta := high-low
    ((2*top*delta-(top-low)^2).toNat,(4*D*delta).toNat)
  else
    ((min top left+min top right).toNat,(4*D).toNat)

/-- Recomputes the affine layer integrals using the isolated-node truncation. -/
def checkHighRow (r : HighRow) : Bool :=
  let x := r.a.num*r.b.den
  let y := r.b.num*r.a.den
  let D : Int := (8*r.a.den*r.b.den : Nat)
  let p : Int := (2*(3*x+y) : Nat)
  let q : Int := (2*(x+3*y) : Nat)
  let s := criticalHighSegments p D
  let t := criticalHighSegments q D
  let layers := (List.range 14).map (fun (k : Nat) =>
    let j := (k : Int)+1
    (highHeight p D j s,highHeight q D j t))
  let (n,d) := layers.foldl (fun v (u,w) => combineFraction v (highLayer u w D)) (0,1)
  let (wn,wd) := widthParts r.a r.b
  validInterval r.a r.b && 46*r.a.den ≤ r.a.num && r.b.num ≤ 54*r.b.den &&
    r.upperDen != 0 && layers.all (fun (u,v) => 0 ≤ 3*u-v && 0 ≤ 3*v-u) &&
    n*wn*r.upperDen ≤ r.upperNum*d*wd*3220

structure FactorialTailRow where
  k : Nat
  upperNum : Nat
  upperDen : Nat
  deriving Repr

def checkFactorialTail (r : FactorialTailRow) : Bool :=
  0 < r.k && r.k ≤ 3 && r.upperDen != 0 &&
    (140-46*r.k)^2*r.upperDen ≤ r.upperNum*6440*r.k

end OddZetaFour.G46.Certificate








