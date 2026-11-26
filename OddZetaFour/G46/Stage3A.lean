import OddZetaFour.G46.Stage2C
import OddZetaFour.G46.Arithmetic.TotalRate
import OddZetaFour.G46.Arithmetic.HighWindowSummation

/-! The Stage 3A checkpoint sums the remaining band estimates and uses the
closed prime gate and the certified strict arithmetic margin. -/

noncomputable section

open Filter
open OddZetaFour.G46.Certificate

namespace OddZetaFour.G46.Arithmetic

/-- A normalized upper rate for the true signed prime sum on one half-open band. -/
def IsBandRate (a b budget : ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ n : ℕ in atTop, scaledCost n a b ≤ budget + δ

def smallBudget : ℝ :=
  (upperRat (smallUnits smallBandRows) (10^18) : ℚ)

def middleBudget : ℝ :=
  (upperSum middleUpper middleBandRows : ℚ)

def shortBelowBudget : ℝ :=
  (upperSum shortUpper shortBelow31 : ℚ)

def shortAboveBudget : ℝ :=
  (upperSum shortUpper shortAbove31 : ℚ)

def highBudget : ℝ :=
  (upperSum highUpper highRows : ℚ) + (upperSum factorialUpper factorialTailRows : ℚ)

/-- The remaining statements linking the certified profiles to the actual
polynomial content. The cutoff at 54 uses the proved pure factorial tail. -/
structure OpenBandRates : Prop where
  small : IsBandRate 0 (11/20) smallBudget
  middle : IsBandRate (11/20) 25 middleBudget
  shortBelow : IsBandRate 25 31 shortBelowBudget
  shortAbove : IsBandRate 31 46 shortAboveBudget
  highSites : IsBandRate 46 54 (highBudget - 3954/3220)

/-- The frozen short and high profiles reduce their rate inputs to
uniformly bounded pointwise errors on the open rooms. -/
theorem openBandRates_of_pointwise_windows
    (hs : IsBandRate 0 (11/20) smallBudget)
    (hm : IsBandRate (11/20) 25 middleBudget)
    {C₁ C₂ : ℝ} (hshort : ShortWindowPointwise C₁) (hhigh : HighWindowPointwise C₂) :
    OpenBandRates := by
  refine ⟨hs, hm, ?_, ?_, ?_⟩
  · have he : shortBelowBudget = 1097/1840 := by
      norm_num [shortBelowBudget, shortBelow31_upper, upperRat, Rat.cast_divInt]
    rw [he]
    exact shortBelow31_rate_of_pointwise hshort
  · have he : shortAboveBudget = 41353/25760 := by
      norm_num [shortAboveBudget, shortAbove31_upper, upperRat, Rat.cast_divInt]
    rw [he]
    exact shortAbove31_rate_of_pointwise hshort
  · have he : highBudget-3954/3220 = 733/3220+3122/(3*3220) := by
      norm_num [highBudget, highRows_upper, factorialTailRows_upper, upperRat, Rat.cast_divInt]
    rw [he]
    exact highSites_rate_of_pointwise hhigh

theorem rate_46_140_of_rate_46_54 (h : IsBandRate 46 54 (highBudget-3954/3220)) :
    IsBandRate 46 140 highBudget := by
  intro δ hδ
  filter_upwards [h (δ/2) (by positivity), largePrimeTail_rate (δ/2) (by positivity)] with n h₁ h₂
  rw [scaledCost_split n 46 54 140 (by norm_num) (by norm_num) (by norm_num)]
  linarith only [h₁, h₂]

theorem eventually_inv_content_le_of_openBandRates (h : OpenBandRates) :
    ∀ᶠ n : ℕ in atTop, |(content n : ℝ)|⁻¹ ≤ Real.exp ((6050/1000 : ℝ)*normalizer n) := by
  apply eventually_inv_content_le_of_band_rates smallBudget middleBudget shortBelowBudget
    shortAboveBudget highBudget _ h.small h.middle h.shortBelow h.shortAbove
    (rate_46_140_of_rate_46_54 h.highSites)
  unfold smallBudget middleBudget shortBelowBudget shortAboveBudget highBudget arithmeticBudget
  push_cast
  linarith

end OddZetaFour.G46.Arithmetic

namespace OddZetaFour.G46.Stage3A

theorem exists_irrational_riemannZeta_seven_to_thirteen_of_analytic_and_band_rates
    (h : Arithmetic.OpenBandRates)
    (analytic : ∀ᶠ n : ℕ in atTop,
      |(fourFunctional n).det| ≤ Real.exp ((-6110 / 1000 : ℝ) * normalizer n)) :
    FourZetaIrrational :=
  Stage2C.exists_irrational_riemannZeta_seven_to_thirteen_of_rates analytic
    (Arithmetic.eventually_inv_content_le_of_openBandRates h)

end OddZetaFour.G46.Stage3A

