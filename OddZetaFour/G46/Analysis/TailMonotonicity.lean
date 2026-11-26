import OddZetaFour.G46.Analysis.VerticalTail

/-! The certified ray derivative majorant decreases after height seven. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Set
open OddZetaSix.B40a.Cert (sampleZ sample_vertical_le sample_lower_y)

theorem verticalSlope_antitone (x : ℝ) :
    AntitoneOn (fun y : ℝ => -2*Real.pi+(126/46)/y+
      (4*(70/46))*‖sampleZ x y‖/(‖sampleZ x y‖^2-3)) (Ici 7) := by
  intro a ha b hb hab
  have hA : 7≤a := ha
  have hA₀ : 0<a := by linarith
  have hA' : 7≤‖sampleZ x a‖ := hA.trans (sample_lower_y x a)
  have hR : ‖sampleZ x a‖≤‖sampleZ x b‖ := by
    have H := sample_vertical_le x a (b-a) hA₀.le (sub_nonneg.mpr hab)
    rwa [show a+(b-a)=b by ring] at H
  have hP : 0<‖sampleZ x a‖^2-3 := by
    have e := pow_le_pow_left₀ (show (0:ℝ)≤7 by norm_num) hA' 2
    linarith
  have hQ := ray_ratio_antitone (by norm_num : (0:ℝ)≤3) (norm_nonneg _) hR hP
  have hD := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤126/46) hA₀ hab
  apply add_le_add (add_le_add_right hD _)
  rw [mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hQ (by norm_num)

end OddZetaFour.G46.Analysis
