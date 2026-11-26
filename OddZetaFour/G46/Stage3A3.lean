import OddZetaFour.G46.Stage3A2
import OddZetaFour.G46.Arithmetic.ShortWindowClosed
import OddZetaFour.G46.Arithmetic.MiddlePointwise
import OddZetaFour.G46.Arithmetic.SmallBandClosed

/-! Complete Stage 3A arithmetic assembly using the actual five band rates. -/

noncomputable section

open Filter

namespace OddZetaFour.G46.Arithmetic

theorem eventually_inv_content_le_of_small_middle
    (hs : IsBandRate 0 (11/20) smallBudget) (hm : MiddleWindowPointwise) :
    ∀ᶠ n : ℕ in atTop,
      |(content n : ℝ)|⁻¹ ≤ Real.exp ((6050/1000 : ℝ)*normalizer n) :=
  eventually_inv_content_le_of_small_middle_short hs hm shortWindowPointwise_actual

theorem eventually_inv_content_le :
    ∀ᶠ n : ℕ in atTop,
      |(content n : ℝ)|⁻¹ ≤ Real.exp ((6050/1000 : ℝ)*normalizer n) :=
  eventually_inv_content_le_of_small_middle small_band_rate middleWindowPointwise_actual

end OddZetaFour.G46.Arithmetic

namespace OddZetaFour.G46.Stage3A

theorem exists_irrational_riemannZeta_seven_to_thirteen_of_analytic_and_small_middle
    (hs : Arithmetic.IsBandRate 0 (11/20) Arithmetic.smallBudget)
    (hm : Arithmetic.MiddleWindowPointwise)
    (analytic : ∀ᶠ n : ℕ in atTop,
      |(fourFunctional n).det| ≤ Real.exp ((-6110/1000 : ℝ)*normalizer n)) :
    FourZetaIrrational :=
  Stage2C.exists_irrational_riemannZeta_seven_to_thirteen_of_rates analytic
    (Arithmetic.eventually_inv_content_le_of_small_middle hs hm)

theorem exists_irrational_riemannZeta_seven_to_thirteen_of_analytic_rate
    (analytic : ∀ᶠ n : ℕ in atTop,
      |(fourFunctional n).det| ≤ Real.exp ((-6110/1000 : ℝ)*normalizer n)) :
    FourZetaIrrational :=
  Stage2C.exists_irrational_riemannZeta_seven_to_thirteen_of_rates analytic
    Arithmetic.eventually_inv_content_le

end OddZetaFour.G46.Stage3A
