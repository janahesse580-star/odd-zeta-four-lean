import OddZetaFour.G46.Analysis.WitnessGeometry

/-! The circle potential under a real displacement of the scaled contour. -/
noncomputable section

namespace OddZetaFour.G46.Analysis

open OddZetaSix.B40a Finset

theorem slope_nonneg : 0 ≤ energyErrorSlope :=
  sum_nonneg fun i _ => div_nonneg (circleMass_pos i).le (circleRadius_pos i).le

theorem potential_shift (z v : ℂ) :
    potential ((z+v)^2) ≤ potential (z^2)+energyErrorSlope*‖v‖*(2*‖z‖+‖v‖) := by
  have hd : ‖(z+v)^2-z^2‖ ≤ ‖v‖*(2*‖z‖+‖v‖) := by
    rw [show (z+v)^2-z^2=v*((z+z)+v) by ring,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg v)
    exact (norm_add_le _ _).trans (by linarith only [norm_add_le z z])
  let d := ‖v‖*(2*‖z‖+‖v‖)
  have H (i : CircleIndex) :
      circleMass i*circlePotential (circleCenter i) (circleRadius i) ((z+v)^2) ≤
      circleMass i*circlePotential (circleCenter i) (circleRadius i) (z^2) +
        circleMass i/circleRadius i*d := by
    have B := (circlePotential_le_add_dist (circleCenter i) (z^2) ((z+v)^2)
      (circleRadius i) (circleRadius_pos i)).trans <|
      add_le_add (le_refl _) (div_le_div_of_nonneg_right hd (circleRadius_pos i).le)
    apply (mul_le_mul_of_nonneg_left B (circleMass_pos i).le).trans_eq
    ring
  have T := sum_le_sum (s:=univ) (fun i _ => H i)
  simp only [sum_add_distrib, ←sum_mul] at T
  apply T.trans_eq
  change _ + energyErrorSlope*d = _
  unfold d potential
  ring

def driftCost : ℝ := 64*(energyErrorSlope+1)

theorem driftCost_nonneg : 0 ≤ driftCost := by
  unfold driftCost
  linarith only [slope_nonneg]

theorem absorb_height (D y : ℝ) (hb : driftCost+1 ≤ 4*D) :
    -4*D*max (y-7) 0 + driftCost*(1+y) ≤ 8*driftCost+7-y := by
  let v := max (y-7) 0
  have h1 : y ≤ 7+v := by linarith only [le_max_left (y-7) 0]
  have hv : 0 ≤ v := le_max_right _ _
  nlinarith only [mul_le_mul_of_nonneg_right hb hv,
    mul_le_mul_of_nonneg_left h1 driftCost_nonneg,h1]

end OddZetaFour.G46.Analysis
