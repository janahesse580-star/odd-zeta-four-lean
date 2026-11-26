import OddZetaFour.G46.Certificate.Analytic

namespace OddZetaFour.G46.Certificate.Analytic

/-- Circle coordinates and radii have denominator 10^9. All masses have a
common denominator, retained as an integer rather than reduced per pair. -/
structure IntCircle where
  x : Int
  y : Int
  radius : Int
  mass : Int
  deriving Inhabited, Repr

def circleScale : Int := 10^9
def massScale : Int := 9999999998

private def matchesScaled (scale v : Int) (q : ℚ) : Bool :=
  v * q.den == q.num * scale

/-- Check that the integer encoding preserves every rational circle exactly. -/
def checkIntCircles (circles : List Circle) (rows : List IntCircle) : Bool :=
  circles.length == rows.length &&
    (circles.zip rows).all fun (c, r) =>
      decide (0 < r.radius ∧ 0 < r.mass) &&
      matchesScaled circleScale r.x c.x && matchesScaled circleScale r.y c.y &&
      matchesScaled circleScale r.radius c.radius && matchesScaled massScale r.mass c.mass

/-- Exact squared Jensen distance in units of 10^-18. -/
def clippedDistanceSq (a b : IntCircle) (opposite : Bool) : Int :=
  let dx := a.x - b.x
  let dy := if opposite then a.y + b.y else a.y - b.y
  max (max (dx*dx + dy*dy) (a.radius*a.radius)) (b.radius*b.radius)

private def rowNumerator (logLower : Int → Int) (a b : IntCircle) (diagonal : Bool) : Int :=
  let same := logLower (100 * clippedDistanceSq a b false)
  let opposite := logLower (100 * clippedDistanceSq a b true)
  (if diagonal then 1 else 2) * a.mass * b.mass * (same + opposite)

/-- Jensen lower bound with one outward-rounded division per row. The logarithm
argument is exact because 10^20 / (10^9)^2 = 100. -/
def intEnergyRowWith (logLower : Int → Int) (cs : List IntCircle) (i : Nat) : Option Int := do
  let a ← cs[i]?
  let numerator := (cs.take i).foldl (fun s b => s + rowNumerator logLower a b false)
    (rowNumerator logLower a a true)
  return numerator / (4 * massScale * massScale)

def checkIntEnergyRow (cs : List IntCircle) (i : Nat) (lower : Int) : Bool :=
  match intEnergyRowWith (fun x => (Bounds.logPoint Bounds.lnTwo x).lo) cs i with
  | none => false
  | some actual => decide (lower ≤ actual)

def checkIntEnergyRows (cs : List IntCircle) : Nat → List Int → Bool
  | _, [] => true
  | i, a :: as => checkIntEnergyRow cs i a && checkIntEnergyRows cs (i+1) as

theorem checkIntEnergyRows_append (cs : List IntCircle) (a b : List Int) (i : Nat) :
    checkIntEnergyRows cs i (a ++ b) =
      (checkIntEnergyRows cs i a && checkIntEnergyRows cs (i+a.length) b) := by
  induction a generalizing i with
  | nil => simp [checkIntEnergyRows]
  | cons a as ih =>
    simp [checkIntEnergyRows, ih, Nat.add_comm, Nat.add_left_comm, Bool.and_assoc]

end OddZetaFour.G46.Certificate.Analytic

