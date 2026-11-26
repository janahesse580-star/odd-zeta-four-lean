import OddZetaFour.G46.Stage3A
import OddZetaFour.G46.Arithmetic.HighWindowPointwise
import OddZetaFour.G46.Arithmetic.MiddleWindowSummation
import OddZetaFour.G46.Arithmetic.ContentZeroBoundary

/-! Remove the large-prime rate from the Stage 3A inputs. -/

noncomputable section

open Filter

namespace OddZetaFour.G46.Arithmetic

theorem high_window_rate :
    IsBandRate 46 54 (highBudget-3954/3220) := by
  have he : highBudget-3954/3220 = 733/3220+3122/(3*3220) := by
    norm_num [highBudget, Certificate.highRows_upper, Certificate.factorialTailRows_upper,
      Certificate.upperRat, Rat.cast_divInt]
  rw [he]
  exact highSites_rate_of_pointwise highWindowPointwise_actual

theorem openBandRates_of_small_middle_short
    (hs : IsBandRate 0 (11/20) smallBudget) (hm : MiddleWindowPointwise)
    {C : ℝ} (hshort : ShortWindowPointwise C) : OpenBandRates := by
  exact openBandRates_of_pointwise_windows hs (middleRate_of_pointwise hm) hshort
    highWindowPointwise_actual

theorem eventually_inv_content_le_of_small_middle_short
    (hs : IsBandRate 0 (11/20) smallBudget) (hm : MiddleWindowPointwise)
    {C : ℝ} (hshort : ShortWindowPointwise C) :
    ∀ᶠ n : ℕ in atTop,
      |(content n : ℝ)|⁻¹ ≤ Real.exp ((6050/1000 : ℝ)*normalizer n) := by
  have h := openBandRates_of_small_middle_short hs hm hshort
  have hbudget : smallBudget + middleBudget + shortBelowBudget + shortAboveBudget +
      highBudget = (Certificate.arithmeticBudget : ℝ) := by
    unfold smallBudget middleBudget shortBelowBudget shortAboveBudget highBudget
      Certificate.arithmeticBudget
    push_cast
    ring
  have hslack : (Certificate.arithmeticBudget : ℝ) + 1/1000 ≤ (6050/1000 : ℝ) := by
    have H := (Rat.cast_le (K := ℝ)).mpr arithmeticBudget_add_slack_le
    norm_num at H ⊢
    exact H
  have ht := rate_46_140_of_rate_46_54 h.highSites
  filter_upwards [eventually_gt_atTop (0 : ℕ), h.small (1/5000) (by norm_num),
    h.middle (1/5000) (by norm_num), h.shortBelow (1/5000) (by norm_num),
    h.shortAbove (1/5000) (by norm_num), ht (1/5000) (by norm_num)]
    with n hn h₁ h₂ h₃ h₄ h₅
  have hrate : scaledCost n 0 140 ≤ (6050/1000 : ℝ) := by
    rw [signedCost_split_five]
    linarith only [h₁, h₂, h₃, h₄, h₅, hbudget, hslack]
  apply inv_content_le_exp_of_signedPrimeBound
  unfold scaledCost at hrate
  exact (div_le_iff₀ (normalizer_pos n hn)).mp hrate

end OddZetaFour.G46.Arithmetic

namespace OddZetaFour.G46.Stage3A

theorem exists_irrational_riemannZeta_seven_to_thirteen_of_analytic_and_remaining_bands
    (hs : Arithmetic.IsBandRate 0 (11/20) Arithmetic.smallBudget)
    (hm : Arithmetic.MiddleWindowPointwise)
    {C : ℝ} (hshort : Arithmetic.ShortWindowPointwise C)
    (analytic : ∀ᶠ n : ℕ in atTop,
      |(fourFunctional n).det| ≤ Real.exp ((-6110/1000 : ℝ)*normalizer n)) :
    FourZetaIrrational :=
  Stage2C.exists_irrational_riemannZeta_seven_to_thirteen_of_rates analytic
    (Arithmetic.eventually_inv_content_le_of_small_middle_short hs hm hshort)

end OddZetaFour.G46.Stage3A

