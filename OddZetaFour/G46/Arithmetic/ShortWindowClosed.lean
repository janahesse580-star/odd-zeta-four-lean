import OddZetaFour.G46.Arithmetic.ShortBandFromNumerator
import OddZetaFour.G46.Arithmetic.ShortRateTransport
import OddZetaFour.G46.Stage3A

/-! The closed short-window pointwise estimate and its two certified rates. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

theorem shortWindowPointwise_actual :
    ShortWindowPointwise (shortUniformWallCharge : ℝ) :=
  shortWindowPointwise_of_numeratorTransport shortNumeratorAt_scaled_room_eq

theorem shortBelow31_rate : IsBandRate 25 31 shortBelowBudget := by
  have he : shortBelowBudget = 1097/1840 := by
    norm_num [shortBelowBudget,Certificate.shortBelow31_upper,Certificate.upperRat,Rat.cast_divInt]
  rw [he]
  exact shortBelow31_rate_of_pointwise shortWindowPointwise_actual

theorem shortAbove31_rate : IsBandRate 31 46 shortAboveBudget := by
  have he : shortAboveBudget = 41353/25760 := by
    norm_num [shortAboveBudget,Certificate.shortAbove31_upper,Certificate.upperRat,Rat.cast_divInt]
  rw [he]
  exact shortAbove31_rate_of_pointwise shortWindowPointwise_actual

theorem short_window_rate : IsBandRate 25 46 (shortBelowBudget+shortAboveBudget) := by
  intro δ hδ
  filter_upwards [shortBelow31_rate (δ/2) (by positivity),
    shortAbove31_rate (δ/2) (by positivity)] with n hlo hhi
  rw [scaledCost_split n 25 31 46 (by norm_num) (by norm_num) (by norm_num)]
  linarith only [hlo,hhi]

end OddZetaFour.G46.Arithmetic
