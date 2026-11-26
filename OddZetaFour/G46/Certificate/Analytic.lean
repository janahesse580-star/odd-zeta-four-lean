import OddZetaFour.G46.Certificate.Analytic.Geometry

namespace OddZetaFour.G46.Certificate.Analytic

private def ratEq (a b : ℚ) : Bool := a.num * b.den == b.num * a.den

private def ratLt (a b : ℚ) : Bool := decide (a.num * b.den < b.num * a.den)

def checkGeometry (knots : List Point) (circles : List Circle) : Bool :=
  let start := knots.headD default
  let massDen : Int := 9999999998
  decide (knots.length = 18 ∧ circles.length = 74) &&
  ratEq start.y 0 && ratLt (31/46) start.x && ratLt start.x (41/46) &&
  (knots.zip knots.tail).all (fun (a,b) => ratLt a.y b.y) &&
  circles.all (fun c => !(ratLt c.y 0) && ratLt 0 c.radius && ratLt 0 c.mass &&
    decide (0 < (Bounds.ofRat c.radius).square.lo) && (massDen % c.mass.den == 0)) &&
  ((circles.map (fun c => massDen / c.mass.den * c.mass.num)).sum == massDen)

private def circleCross (ln2 : Bounds) (a b : Circle) (opposite : Bool) : Bounds :=
  let dx := Bounds.ofRat (a.x-b.x)
  let dy := Bounds.ofRat (if opposite then a.y+b.y else a.y-b.y)
  let aa := (Bounds.ofRat a.radius).square
  let bb := (Bounds.ofRat b.radius).square
  let d := (dx.square+dy.square).maxWith aa |>.maxWith bb
  (d.ln ln2).divInt 2

/-- Jensen lower bound from one row of the probability circle energy. -/
def energyRowLower (ln2 : Bounds) (circles : List Circle) (i : Nat) : Option Int :=
  (circles[i]?).map fun a =>
    let terms := (circles.take (i+1)).zipIdx
    (terms.foldl (fun s (b,j) =>
      let factor := Bounds.ofRat (a.mass*b.mass / (if i=j then 2 else 1))
      s + factor * (circleCross ln2 a b false + circleCross ln2 a b true)) (Bounds.point 0)).lo

def checkEnergyRow (circles : List Circle) (i : Nat) (lower : Int) : Bool :=
  match energyRowLower Bounds.lnTwo circles i with
  | none => false
  | some actual => decide (lower ≤ actual)

def checkEnergyRows (circles : List Circle) : Nat → List Int → Bool
  | _, [] => true
  | i, a :: as => checkEnergyRow circles i a && checkEnergyRows circles (i+1) as

theorem checkEnergyRows_append (cs : List Circle) (a b : List Int) (i : Nat) :
    checkEnergyRows cs i (a ++ b) =
      (checkEnergyRows cs i a && checkEnergyRows cs (i+a.length) b) := by
  induction a generalizing i with
  | nil => simp [checkEnergyRows]
  | cons a as ih =>
    simp [checkEnergyRows, ih, Nat.add_comm, Nat.add_left_comm, Bool.and_assoc]

def constantUpper (lowerEnergy : Int) : Int :=
  let ln2 := Bounds.lnTwo
  let one := Bounds.ofInt 1
  let constant := rho * (Bounds.ofInt 3 - (twiceRho.ln ln2).scale 2)
    - rho * Bounds.point lowerEnergy
  (phaseBlocks.foldl (fun s b =>
    let l := Bounds.ofRat (b.right-b.left)
    s - (l*((l.ln ln2)-one)).scale b.weight) constant).hi

def checkConstant (lowerEnergy upper : Int) : Bool :=
  decide (constantUpper lowerEnergy ≤ upper)

def checkTail (knots : List Point) (circles : List Circle) (upper : Int) : Bool :=
  match knots.getLast? with
  | none => false
  | some k => match tailUpper Bounds.piBounds (reflectedCircles circles) k with
    | some derivativeUpper => decide (derivativeUpper ≤ upper ∧ upper < 0)
    | none => false

def panelScalarUpper (ln2 pi : Bounds) (knots : List Point) (circles : List WeightedCircle)
    (p : Panel) : Option Int := do
  let a ← knots[p.edge]?
  let b ← knots[p.edge+1]?
  let u := lerp a b p.left
  let v := lerp a b p.right
  let lower ← lowerSecond circles u v
  return chordUpper (endpoint ln2 pi circles u) (endpoint ln2 pi circles v) lower

def checkPanels (knots : List Point) (circles : List Circle) (upper : Int)
    (panels : List Panel) : Bool :=
  let ln2 := Bounds.lnTwo
  let pi := Bounds.piBounds
  let cs := reflectedCircles circles
  panels.all fun p =>
    !ratLt p.left 0 && ratLt p.left p.right && !ratLt 1 p.right &&
    match panelScalarUpper ln2 pi knots cs p with
    | some actual => decide (actual ≤ upper)
    | none => false

theorem checkPanels_append (ks : List Point) (cs : List Circle) (cap : Int) (a b : List Panel) :
    checkPanels ks cs cap (a ++ b) = (checkPanels ks cs cap a && checkPanels ks cs cap b) := by
  simp [checkPanels, List.all_append]

def panelPartitionAux : Nat → ℚ → Nat → List Panel → Bool
  | edge, left, endEdge, [] => decide (edge = endEdge) && ratEq left 0
  | edge, left, endEdge, panel :: rest =>
    decide (edge = panel.edge) && ratEq left panel.left && ratLt panel.left panel.right &&
    !ratLt 1 panel.right &&
    if ratEq panel.right 1 then panelPartitionAux (edge+1) 0 endEdge rest
    else panelPartitionAux edge panel.right endEdge rest

def checkPanelPartition (knots : List Point) (panels : List Panel) : Bool :=
  decide (panels.length ≤ 600) && panelPartitionAux 0 0 (knots.length-1) panels

structure PanelBound where
  left : Int
  right : Int
  lowerSecond : Int
  deriving Repr

def PanelBound.valid (actual proposed : PanelBound) : Bool :=
  decide (actual.left ≤ proposed.left ∧ actual.right ≤ proposed.right ∧
    proposed.lowerSecond ≤ actual.lowerSecond)

def PanelBound.add (a b : PanelBound) : PanelBound :=
  ⟨a.left+b.left, a.right+b.right, a.lowerSecond+b.lowerSecond⟩

def checkedChord (upper : Int) (phase : PanelBound) (parts : List PanelBound) : Bool :=
  let v := parts.foldl PanelBound.add phase
  decide (chordUpper v.left v.right v.lowerSecond ≤ upper)

private def endpoints (knots : List Point) (p : Panel) : Option (Point × Point) := do
  let a ← knots[p.edge]?
  let b ← knots[p.edge+1]?
  if !(ratLt p.left 0) && ratLt p.left p.right && !(ratLt 1 p.right) then
    some (lerp a b p.left, lerp a b p.right)
  else none

def checkPhasePanel (knots : List Point) (p : Panel) (proposed : PanelBound) : Bool :=
  ((do
    let (u,v) ← endpoints knots p
    let lower ← phaseSecond u v
    let a := phaseEndpoint Bounds.lnTwo Bounds.piBounds u
    let b := phaseEndpoint Bounds.lnTwo Bounds.piBounds v
    return (⟨a,b,lower⟩ : PanelBound).valid proposed) : Option Bool).getD false

def checkCirclePanel (knots : List Point) (p : Panel) (circles : List Circle)
    (proposed : PanelBound) : Bool :=
  ((do
    let (u,v) ← endpoints knots p
    let cs := reflectedCircles circles
    let lower ← circleSecond cs u v
    return (⟨circleEndpoint Bounds.lnTwo cs u, circleEndpoint Bounds.lnTwo cs v,
      lower⟩ : PanelBound).valid proposed) : Option Bool).getD false

end OddZetaFour.G46.Certificate.Analytic
