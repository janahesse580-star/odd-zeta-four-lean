import OddZetaFour.G46.Stage2B
import OddZetaFour.G46.Padic.Stage2C.ConcreteCollisions

/-! Discharge the pointwise prime gate, leaving only the two Stage 3 rates. -/

open Filter OddZetaSix

namespace OddZetaFour.G46

theorem pointwisePrimeGate : PointwisePrimeGate := by
  apply Padic.pointwisePrimeGate_of_windowDecompositions
  intro n hp q hq
  let : Fact (Padic.windowPrime n).Prime := hp
  exact Padic.windowDecomposition_of_collision_folds n q hq
    (fun r ha => Padic.collision_foldWindow n r ha q hq)

theorem Stage2C.exists_irrational_riemannZeta_seven_to_thirteen_of_rates
    (analytic : ∀ᶠ n : ℕ in atTop,
      |(fourFunctional n).det| ≤ Real.exp ((-6110 / 1000 : ℝ) * normalizer n))
    (arithmetic : ∀ᶠ n : ℕ in atTop,
      |(content n : ℝ)|⁻¹ ≤ Real.exp ((6050 / 1000 : ℝ) * normalizer n)) :
    FourZetaIrrational :=
  exists_irrational_riemannZeta_seven_to_thirteen_of_gate_and_rates pointwisePrimeGate analytic arithmetic

end OddZetaFour.G46
