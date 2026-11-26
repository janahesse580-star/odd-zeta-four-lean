import OddZetaFour.G46.Assembly
import OddZetaFour.G46.Identity.Protection
import OddZetaFour.G46.Padic.BlockAssembly
import OddZetaFour.G46.Padic.IsolatedBlock
import OddZetaFour.G46.Padic.LocalBlocks
import OddZetaFour.G46.Padic.LocalExpansion
import OddZetaFour.G46.Padic.PairedResidue
import OddZetaFour.G46.Padic.PrimeGate
import OddZetaFour.G46.Padic.ReflectedMoments
import OddZetaFour.G46.Padic.ReflectedPrincipal
import OddZetaFour.G46.Padic.RegularPrincipal
import OddZetaFour.G46.Padic.WindowHermite

/-! G46 assembly with the exact fourth-derivative identity discharged. -/

open Filter

namespace OddZetaFour.G46

theorem primeIndex_preconditions {n : ℕ} (hp : (primeIndex n).Prime) :
    Even n ∧ 2 ≤ n ∧ 79 ≤ primeIndex n :=
  ⟨Nat.even_iff.mpr (Padic.window_even hp), Padic.window_n_ge hp, Padic.windowPrime_ge hp⟩

theorem exists_irrational_riemannZeta_seven_to_thirteen_of_gate_and_rates
    (gate : PointwisePrimeGate)
    (analytic : ∀ᶠ n : ℕ in atTop,
      |(fourFunctional n).det| ≤ Real.exp ((-6110 / 1000 : ℝ) * normalizer n))
    (arithmetic : ∀ᶠ n : ℕ in atTop,
      |(content n : ℝ)|⁻¹ ≤ Real.exp ((6050 / 1000 : ℝ) * normalizer n)) :
    FourZetaIrrational :=
  exists_irrational_riemannZeta_seven_to_thirteen_of_inputs Hpoly_det_eval gate analytic arithmetic

end OddZetaFour.G46
