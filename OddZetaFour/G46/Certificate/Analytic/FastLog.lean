import OddZetaFour.G46.Certificate.Analytic.Bounds

namespace OddZetaFour.G46.Certificate.Analytic

/-- Outward-rounded bounds on log 2, verified against the reference checker. -/
def fastLnTwo : Bounds := ⟨69314718055994529941, 69314718055994531942⟩

/-- Lower bounds in fixed-point units for log(1 + i/16), for 0 ≤ i < 16. -/
def logAnchorLowers : List Int := [0, 6062462181643483258, 11778303565638344453, 17185025692665921234, 22314355131420974576, 27193371548364174883, 31845373111853460581, 36290549368936844313, 40546510810816437197, 44628710262841950153, 48550781578170079780, 52324814376454782651, 55961578793542267627, 59470710774669277951, 62860865942237412774, 66139848224536499826]

def checkFastLogConstants : Bool :=
  decide (fastLnTwo.lo ≤ Bounds.lnTwo.lo ∧ Bounds.lnTwo.hi ≤ fastLnTwo.hi) &&
    logAnchorLowers.length == 16 &&
    ((List.range 16).zip logAnchorLowers).all fun (i,a) =>
      decide (a ≤ (Bounds.logPoint Bounds.lnTwo ((16+(i : Int))*unit/16)).lo)

theorem fastLogConstantsChecked : checkFastLogConstants = true := by
  decide +kernel

/-- Lower rounded sum of the first five positive terms of
2*atanh((n-d)/(n+d)). Here 0 ≤ n-d and 0 < d. -/
private def logRatioLower (n d : Int) : Int :=
  let z := ((n-d)*unit)/(n+d)
  let zz := z*z/unit
  ((List.range 5).foldl (fun (t, s) j =>
    (t*zz/unit, s+2*t/(2*(j : Int)+1))) (z,0)).2

/-- Integer logarithm lower bound. First remove an exact power of two; select
the grid point immediately to the left of the normalized input, and apply the
positive atanh series to the remaining ratio. The ratio lies in [1,17/16].
The range guard falls back to the reference when the reduction is out of range. -/
def fastLogLo (x : Int) : Int :=
  let initial : Int := (Nat.log2 x.toNat : Int) - Nat.log2 unit.toNat
  let power : Int := 2 ^ initial.natAbs
  let smaller := if initial < 0 then x * power < unit else x < unit * power
  let e := if smaller then initial - 1 else initial
  let power : Int := 2 ^ e.natAbs
  let (n,d) := if e < 0 then (x*power,unit) else (x,unit*power)
  if d ≤ n ∧ n < 2*d then
    let i := 16*(n-d)/d
    let anchor := logAnchorLowers[i.toNat]!
    let binary := e * (if e < 0 then fastLnTwo.hi else fastLnTwo.lo)
    binary + anchor + logRatioLower (16*n) ((16+i)*d)
  else (Bounds.logPoint Bounds.lnTwo x).lo

end OddZetaFour.G46.Certificate.Analytic

