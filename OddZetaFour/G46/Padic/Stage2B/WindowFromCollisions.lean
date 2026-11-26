import OddZetaFour.G46.Padic.Stage2B.ConcreteFolds
import OddZetaFour.G46.Padic.Stage2B.IsolatedWindow

/-! Once the isolated rooms are discharged, only the collision rooms enter
the pointwise gate. -/

noncomputable section
open OddZetaSix

namespace OddZetaFour.G46.Padic

theorem windowDecomposition_of_collision_folds (n : ℕ) [hp : Fact (windowPrime n).Prime]
    (q : Fin 4 → ℚ) (hq : ∀ j, q j ∈ sixGateIntegralRing (windowPrime n))
    (hcollision : ∀ r : FoldedRadius n, 16*n < r.val → Nonempty (FoldWindow n q r)) :
    Nonempty (@WindowDecomposition n q hp) := by
  apply windowDecomposition_of_singular_folds n q hq
  intro r hlo
  by_cases hi : r.val ≤ 16*n
  · exact isolated_foldWindow n r hlo hi q hq
  · exact hcollision r (Nat.lt_of_not_ge hi)

end OddZetaFour.G46.Padic
