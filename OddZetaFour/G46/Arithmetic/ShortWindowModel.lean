import OddZetaFour.G46.Arithmetic.ShortWindowRate

/-! The affine witness determined by the certified short-window row. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Certificate
open scoped Interval

def shortNumeratorAt (r : ShortRow) (p D : ℤ) : ℤ :=
  let walls := 0 :: (p/2) :: endpoints.map (fun v => min ((v*D)%p) ((-v*D)%p))
  let isolated := 31*r.a.den ≤ r.a.num
  let kmax := (140*D/p).toNat
  let basis : Int := (List.range (kmax-r.q)).foldl (fun b j => b+140*D-
    (r.q+j+1 : Nat)*p) 0
  let penalty : Int := (segments walls).foldl (fun s (l,u) =>
    s+(u-l)*shortPenalty ((l+u)/2) p D r.q r.cutoff isolated) 0
  basis-70*D*r.cutoff+penalty

theorem shortNumeratorAt_midpoint (r : ShortRow) :
    shortNumeratorAt r (midpointParts r.a r.b).1 (midpointParts r.a r.b).2 =
      shortMidNumerator r := by
  unfold shortMidNumerator
  cases midpointParts r.a r.b
  rfl

def shortQuarterPoints (r : ShortRow) : ℤ × ℤ :=
  let x := r.a.num*r.b.den
  let y := r.b.num*r.a.den
  ((4*(3*x+y) : Nat),(4*(x+3*y) : Nat))

def shortAffineSlope (r : ShortRow) : ℝ :=
  let D := 2*(midpointParts r.a r.b).2
  let (p₁,p₂) := shortQuarterPoints r
  ((shortNumeratorAt r p₂ D : ℝ)-(shortNumeratorAt r p₁ D : ℝ))/
    (((D : ℝ)*(endpoint r.b-endpoint r.a))/2)

def shortAffineIntercept (r : ShortRow) : ℝ :=
  shortMidRate r-shortAffineSlope r*((endpoint r.a+endpoint r.b)/2)

def shortAffineRate (r : ShortRow) (P : ℝ) : ℝ :=
  shortAffineSlope r*P+shortAffineIntercept r

theorem shortAffineRate_continuous (r : ShortRow) : Continuous (shortAffineRate r) := by
  unfold shortAffineRate
  fun_prop

theorem shortAffineRate_midpoint (r : ShortRow) :
    shortAffineRate r ((endpoint r.a+endpoint r.b)/2) = shortMidRate r := by
  unfold shortAffineRate shortAffineIntercept
  ring

/-- The three exact arithmetic samples lie on the chosen affine line. -/
def checkShortQuarterAverage (r : ShortRow) : Bool :=
  let D := 2*(midpointParts r.a r.b).2
  let (p₁,p₂) := shortQuarterPoints r
  decide (shortNumeratorAt r p₁ D + shortNumeratorAt r p₂ D = 4*shortMidNumerator r)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem shortQuarterAverage_checked :
    shortRows.all checkShortQuarterAverage = true := by
  decide +kernel

theorem shortAffineRate_integral (r : ShortRow) (hr : r ∈ shortRows) :
    (∫ P in endpoint r.a..endpoint r.b, shortAffineRate r P) / 3220 ≤ (shortUpper r : ℝ) :=
  short_affine_integral_le (List.all_eq_true.mp shortWindow_checked r hr)
    (shortAffineSlope r) (shortAffineIntercept r) (shortAffineRate_midpoint r)

theorem shortBelow31_affine_integral_budget :
    (shortBelow31.map (fun r =>
      (∫ P in endpoint r.a..endpoint r.b, shortAffineRate r P)/3220)).sum ≤
      (1097/1840 : ℝ) := by
  have h := rowSum_le_upperSum shortBelow31 _ shortUpper
    (fun r hr => shortAffineRate_integral r (List.mem_of_mem_take hr))
  simpa [shortBelow31_upper,upperRat,Rat.cast_divInt] using h

theorem shortAbove31_affine_integral_budget :
    (shortAbove31.map (fun r =>
      (∫ P in endpoint r.a..endpoint r.b, shortAffineRate r P)/3220)).sum ≤
      (41353/25760 : ℝ) := by
  have h := rowSum_le_upperSum shortAbove31 _ shortUpper
    (fun r hr => shortAffineRate_integral r (List.mem_of_mem_drop hr))
  simpa [shortAbove31_upper,upperRat,Rat.cast_divInt] using h

end OddZetaFour.G46.Arithmetic
