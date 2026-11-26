import OddZetaFour.G46.Analysis.FastLogSound
import OddZetaFour.G46.Analysis.WitnessVandermonde

/-! The frozen clipped integer distances give valid Jensen lower bounds
for all four orientations of a pair of folded circles. -/

noncomputable section
namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open OddZetaSix.B40a.Orbit (interaction)

theorem clippedDistanceSq_pos (i j : Fin Generated.intCircles.length) (b : Bool) :
    0 < clippedDistanceSq (rawCircle i) (rawCircle j) b := by
  apply lt_of_lt_of_le (mul_pos (rawCircle_valid j).1 (rawCircle_valid j).1)
  exact le_max_right _ _

theorem clippedDistanceSq_sound (i j : Fin Generated.intCircles.length) (a b : Bool) :
    (↑(100*clippedDistanceSq (rawCircle i) (rawCircle j) (a != b)):ℝ)/unit =
      max (max (‖circleCenter (i,a)-circleCenter (j,b)‖^2) (circleRadius (i,a)^2))
        (circleRadius (j,b)^2) := by
  cases a <;> cases b <;>
    simp only [clippedDistanceSq,circleCenter,circleRadius,Complex.sq_norm,
      Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Bool.false_bne,Bool.true_bne,Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,
      Int.cast_max,Int.cast_mul,Int.cast_sub,Int.cast_add,Int.cast_neg,Int.cast_ofNat]
  all_goals
    have hs : (0:ℝ) < (circleScale:ℝ)^2 := by norm_num [circleScale]
    have hf : (100:ℝ)/unit = ((circleScale:ℝ)^2)⁻¹ := by norm_num [unit,circleScale]
    rw [mul_comm (100:ℝ),mul_div_assoc,hf,←div_eq_mul_inv]
    rw [←max_div_div_right hs.le,←max_div_div_right hs.le]
    congr 2 <;> field_simp [show (circleScale:ℝ) ≠ 0 by norm_num [circleScale]] <;> ring

theorem clippedDistanceSq_log_bound (i j : Fin Generated.intCircles.length) (a b : Bool) :
    (fastLogLo (100*clippedDistanceSq (rawCircle i) (rawCircle j) (a != b)) : ℝ)/(2*unit) ≤
      interaction (circleCenter (i,a)) (circleCenter (j,b))
        (circleRadius (i,a)) (circleRadius (j,b)) := by
  have hg := fastLogLo_sound
    (mul_pos (by decide : (0:ℤ)<100) (clippedDistanceSq_pos i j (a != b)))
  rw [clippedDistanceSq_sound] at hg
  have hh := interaction_ge_log_clipped_square (circleCenter (i,a)) (circleCenter (j,b))
    (circleRadius_pos (i,a)) (circleRadius_pos (j,b))
  apply (div_le_iff₀ (by positivity [unit_pos])).2
  exact hg.trans (by linarith only [mul_le_mul_of_nonneg_left hh unit_pos.le])

end OddZetaFour.G46.Analysis
