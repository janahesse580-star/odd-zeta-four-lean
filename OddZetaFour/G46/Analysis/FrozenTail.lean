import OddZetaFour.G46.Analysis.VerticalTail
import OddZetaFour.G46.Analysis.WitnessGeometry

/-! The frozen Jensen circles satisfy the tail disk hypotheses. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open OddZetaSix.B40a.Cert (sampleZ)
open Finset

private theorem radius_and_center_checked :
    Generated.intCircles.all (fun c =>
      decide (c.radius≤circleScale ∧ |c.x|+|c.y|≤3*circleScale)) = true := by
  decide +kernel

theorem circleRadius_le_one (i : CircleIndex) : circleRadius i ≤ 1 := by
  have hi := (of_decide_eq_true (List.all_eq_true.mp radius_and_center_checked _
    (List.get_mem _ i.1)) :
      (rawCircle i.1).radius≤circleScale ∧ |(rawCircle i.1).x|+|(rawCircle i.1).y|≤3*circleScale).1
  exact (div_le_one (by norm_num [circleScale])).mpr (by exact_mod_cast hi)

theorem circleCenter_norm_le_three (i : CircleIndex) : ‖circleCenter i‖ ≤ 3 := by
  have hi := (of_decide_eq_true (List.all_eq_true.mp radius_and_center_checked _
    (List.get_mem _ i.1)) :
      (rawCircle i.1).radius≤circleScale ∧ |(rawCircle i.1).x|+|(rawCircle i.1).y|≤3*circleScale).2
  let x := (rawCircle i.1).x
  let y := (rawCircle i.1).y
  let s := (circleScale:ℝ)
  have hs : 0<s := by norm_num [s,circleScale]
  have hre : circleCenter i = ((x:ℝ)/s:ℝ) +
      (((if i.2 then -(y:ℝ) else (y:ℝ))/s:ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> by_cases h : i.2=true <;>
      simp [h,circleCenter,x,y,s,Complex.mul_re,Complex.mul_im]
  have habs : |(x:ℝ)|+|(y:ℝ)| ≤ 3*s := by
    unfold x y s
    exact_mod_cast hi
  rw [hre]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_div,abs_of_pos hs,←add_div]
  apply (div_le_iff₀ hs).mpr
  by_cases h : i.2=true <;> simpa [h] using habs

theorem frozen_vertical_field_le (x y : ℝ) (hy : 7≤y) :
    phase (sampleZ x y) + (140/46)*potential ((sampleZ x y)^2) ≤
      phase (sampleZ x 7) + (140/46)*potential ((sampleZ x 7)^2) - 4*(y-7) := by
  have H := vertical_field_le (Finset.univ : Finset CircleIndex) circleCenter circleRadius circleMass
    (fun i _=>circleCenter_norm_le_three i) (fun i _=>⟨circleRadius_pos i,circleRadius_le_one i⟩)
    (fun i _=>(circleMass_pos i).le) circleMass_sum x y hy
  have hy₀ : 0 ≤ y := by linarith
  simpa [phase, sampleZ, abs_of_nonneg hy₀, potential] using H

end OddZetaFour.G46.Analysis
