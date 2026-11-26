import OddZetaFour.G46.Assembly
import OddZetaFour.G46.Padic.Basis
import OddZetaFour.G46.Padic.MatrixPerturbation

/-! Global transfer from a local-block decomposition of the actual G46 moments. -/

noncomputable section
open OddZetaSix

namespace OddZetaFour.G46.Padic

/-- The matrices and identities required for the G46 gate at one specialization.
The local Laurent formulas are responsible for constructing this decomposition. -/
structure WindowDecomposition (n : ℕ) (q : Fin 4 → ℚ) [Fact (primeIndex n).Prime] where
  Y : Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℚ
  D : Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℚ
  scaledInverse : Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℚ
  remainder : Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℚ
  Y_integral : IntegralMatrix (primeIndex n) Y
  Y_det_ne_zero : Y.det ≠ 0
  Y_det_unit : padicValRat (primeIndex n) Y.det = 0
  scaledInverse_integral : IntegralMatrix (primeIndex n) scaledInverse
  remainder_integral : IntegralMatrix (primeIndex n) remainder
  scaledInverse_eq : D * scaledInverse = (primeIndex n : ℚ)^5 • 1
  moment_eq : (Hpow n).map (MvPolynomial.eval q) =
    Y * D * Y.transpose + (primeIndex n : ℚ)^6 • remainder

theorem hpow_det_ne_zero_of_windowDecomposition (n : ℕ) [Fact (primeIndex n).Prime]
    (q : Fin 4 → ℚ) (d : WindowDecomposition n q) :
    ((Hpow n).map (MvPolynomial.eval q)).det ≠ 0 :=
  det_ne_zero_of_window_split (primeIndex n) _ d.Y d.D d.scaledInverse d.remainder
    d.Y_integral d.Y_det_ne_zero d.Y_det_unit d.scaledInverse_integral d.remainder_integral
    d.scaledInverse_eq d.moment_eq

theorem pointwisePrimeGate_of_windowDecompositions
    (h : ∀ (n : ℕ) [Fact (primeIndex n).Prime] (q : Fin 4 → ℚ),
      (∀ i, q i ∈ sixGateIntegralRing (primeIndex n)) → Nonempty (WindowDecomposition n q)) :
    PointwisePrimeGate := by
  intro n hp q hq
  obtain ⟨d⟩ := h n q hq
  exact Hpoly_eval_nonzero_of_Hpow n q (hpow_det_ne_zero_of_windowDecomposition n q d)

end OddZetaFour.G46.Padic
