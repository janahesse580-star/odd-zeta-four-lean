import OddZetaFour.G46.Padic.Stage2B.WindowFromFolds
import OddZetaFour.G46.Padic.Stage2B.IsolatedFold

/-! The actual regular rooms of the G46 matrix require no selected jets. -/

noncomputable section
open Matrix Polynomial OddZetaSix

namespace OddZetaFour.G46.Padic

theorem regular_foldWindow (n : ℕ) (q : Fin 4 → ℚ) [Fact (windowPrime n).Prime]
    (hq : ∀ i, q i ∈ sixGateIntegralRing (windowPrime n))
    (r : FoldedRadius n) (hr : r.val ≤ 8*n) : Nonempty (FoldWindow n q r) := by
  have hm : windowHeadMultiplicity n r = 0 := by
    simp [windowHeadMultiplicity,zoneAt,hr,zoneHead]
  have he (i j : Fin (fourRank n)) : ∃ y : ℚ, y ∈ sixGateIntegralRing (windowPrime n) ∧
      foldedMomentMatrix n q r i j = (windowPrime n : ℚ)^6*y :=
    regular_folded_moment_prime_pow_six n r hr q hq _ _
      (polyInSubring_pow polyInSubring_X _) (polyInSubring_pow polyInSubring_X _)
  choose R hR hE using he
  refine foldWindow_of_empty_head n q r hm R hR ?_
  ext i j
  exact hE i j

theorem windowDecomposition_of_singular_folds (n : ℕ) [hp : Fact (windowPrime n).Prime]
    (q : Fin 4 → ℚ) (hq : ∀ i, q i ∈ sixGateIntegralRing (windowPrime n))
    (hsing : ∀ (r : FoldedRadius n), 8*n < r.val → Nonempty (FoldWindow n q r)) :
    Nonempty (@WindowDecomposition n q hp) := by
  classical
  apply windowDecomposition_of_folds n q
  intro r
  by_cases hr : r.val ≤ 8*n
  · exact Classical.choice (regular_foldWindow n q hq r hr)
  · exact Classical.choice (hsing r (Nat.lt_of_not_ge hr))

end OddZetaFour.G46.Padic
