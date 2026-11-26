import OddZetaFour.G46.Padic.Stage2B.CollisionBlock
import OddZetaFour.G46.Padic.Stage2C.Collision66Window
import OddZetaFour.G46.Padic.Stage2C.CollisionMoment

/-! Instantiate the four collision blocks on the monomials of the frozen matrix. -/

noncomputable section
open Polynomial OddZetaSix

namespace OddZetaFour.G46.Padic

theorem collision_foldWindow (n : ℕ) [Fact (windowPrime n).Prime]
    (r : FoldedRadius n) (ha : 16*n < r.val) (q : Fin 4 → ℚ)
    (hq : ∀ j, q j ∈ sixGateIntegralRing (windowPrime n)) :
    Nonempty (FoldWindow n q r) := by
  have heven (i : ℕ) : ((X : ℚ[X])^(2*i)).comp (-X) = X^(2*i) := by
    rw [pow_comp,X_comp]
    exact (show Even (2*i) from ⟨i,by omega⟩).neg_pow X
  have hm (i j : Fin (fourRank n)) :=
    foldedMoment_eq_collisionRawLocalQuotient_add_p6 n r ha q hq (X^(2*i.val)) (X^(2*j.val))
      (heven i.val) (heven j.val) (polyInSubring_pow polyInSubring_X _) (polyInSubring_pow polyInSubring_X _)
  by_cases hc : collisionCaseAt n r.val = .c66
  · exact foldWindow_of_collision66_formula n q r ha hc hq hm
  · apply foldWindow_of_full_collision_formula n q r ha hc hq
    intro i j
    obtain ⟨e, he, h⟩ := hm i j
    rw [collisionRawLocalQuotient_rescale (by have := r.isLt; omega) ha] at h
    exact ⟨e, he, h⟩

end OddZetaFour.G46.Padic
