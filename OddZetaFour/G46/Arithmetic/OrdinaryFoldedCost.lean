import OddZetaFour.G46.Arithmetic.EvenFoldBounds
import OddZetaFour.G46.Arithmetic.FoldedSlotBounds
import OddZetaFour.G46.Arithmetic.FoldedAliasCongruences

/-! The first-layer estimate on the actual ordinary-middle determinant.
All geometric counts are isolated in the two local hypotheses. -/

noncomputable section

open Finset Polynomial OddZetaSix

namespace OddZetaFour.G46.Arithmetic

def diagonalClassCost (n p : ℕ) (M z : ℤ) : ℤ :=
  max 0 (4 + M - z - padicValRat p (normalization n))

/-- The contribution of a tested slot to the cost after folding the row degree. -/
def ordinaryFoldedSlotCost (n p q : ℕ) (hp : 0 < p)
    (M z : Fin (p/2+1) → ℤ) (j : FoldedSlot n p hp) : ℚ :=
  (diagonalClassCost n p (M j.1) (z j.1) : ℚ) -
    2 * ((j.2.val : ℚ) - min (evenFoldSlotDegree n p hp j : ℚ) (q : ℚ))

/-- A fixed cutoff in the folded cost histogram bounds the signed valuation
of the concrete E-basis matrix, simultaneously in every zeta coordinate. -/
theorem signedPrimeExponent_le_ordinaryFoldedCost (n p q : ℕ) [Fact p.Prime]
    (hp : 0 < p) (hp2 : 2 < p) (hsq : 140*n < p^2)
    (shifts : Fin (p/2+1) → ℤ) (M z : Fin (p/2+1) → ℤ) (cutoff : ℚ)
    (hcut : 0 ≤ cutoff)
    (hshift : ∀ r, (p : ℤ) ∣ shifts r-(r.val : ℤ)^2)
    (hcong : ∀ r k, k ∈ poleFiber n p hp r → (p : ℤ) ∣ ((center n : ℤ)-k)^2-shifts r)
    (hM : ∀ r k, k ∈ poleFiber n p hp r →
      cofactorAliasMultiplicity n p k+(poleOrder n k : ℤ) ≤ M r)
    (hz : ∀ r k, k ∈ poleFiber n p hp r → z r ≤ numeratorAliasCount n p (-(k : ℤ))) :
    signedPrimeExponent n p ≤
      (((fourRank n : ℚ)*cutoff + ∑ j, max 0 (ordinaryFoldedSlotCost n p q hp M z j-cutoff)) +
         2*∑ i : Fin (fourRank n), max 0 (((2*i.val/p : ℕ) : ℚ)-q) : ℚ) := by
  let s (j : FoldedSlot n p hp) : ℚ :=
    -(diagonalClassCost n p (M j.1) (z j.1) : ℚ)+2*(j.2.val : ℚ)
  have hlocal (r : Fin (p/2+1)) (a b : Fin (fiberDegree n p hp r)) :
      GaussAtLeast p ((s ⟨r,a⟩+s ⟨r,b⟩)/2) (foldedMomentBlockAt n p hp shifts r a b) := by
    simp only [foldedMomentBlockAt, fiberBasisAt, ← pow_add]
    have h := squareMomentOn_gauss_diagonal n p (a.val+b.val) (by omega) (poleFiber n p hp r)
      (fun k hk => (mem_filter.mp hk).1) (shifts r) (z r) (M r)
      (hcong r) (hz r) (hM r)
    apply gaussAtLeast_mono h
    have hb := le_max_right 0 (4+M r-z r-padicValRat p (normalization n))
    have hb' : (4 : ℚ)+(M r : ℚ)-(z r : ℚ)-(padicValRat p (normalization n) : ℚ) ≤
        (diagonalClassCost n p (M r) (z r) : ℚ) := by
      unfold diagonalClassCost
      exact_mod_cast hb
    dsimp only [s]
    push_cast
    linarith only [hb']
  have hdet := Hpoly_gauss_of_signedFoldedBlocksAt n p q hp hp2 hsq.le
    shifts hshift s (-cutoff) hlocal
  apply signedPrimeExponent_le_of_Hpoly_gauss
  · positivity
  · convert hdet using 2
    have he (j : FoldedSlot n p hp) :
        -cutoff-(s j-2*min (evenFoldSlotDegree n p hp j : ℚ) q) =
          ordinaryFoldedSlotCost n p q hp M z j-cutoff := by
      unfold s ordinaryFoldedSlotCost
      ring
    simp only [he]
    ring

/-- The histogram bound with the actual pole and zero residue counts as weights. -/
theorem signedPrimeExponent_le_actualOrdinaryHistogram (n p q : ℕ) [Fact p.Prime]
    (hp : 0 < p) (hp2 : 2 < p) (hsq : 140*n < p^2) (cutoff : ℚ)
    (hcut : 0 ≤ cutoff) :
    signedPrimeExponent n p ≤
      (((fourRank n : ℚ)*cutoff + ∑ j, max 0
        (ordinaryFoldedSlotCost n p q hp
          (fun r => poleAliasMultiplicity n p r.val)
          (fun r => centeredZeroAliases n p r.val) j-cutoff)) +
        2*∑ i : Fin (fourRank n), max 0 (((2*i.val/p : ℕ) : ℚ)-q) : ℚ) := by
  exact signedPrimeExponent_le_ordinaryFoldedCost n p q hp hp2 hsq
    (fun r => (r.val : ℤ)^2) _ _ cutoff hcut
    (fun r => by simp) (fun r k h => poleFiber_square_congruence n p k hp r h)
    (fun r k h => (poleFiber_alias_counts n p k hp r h).1.le)
    (fun r k h => (poleFiber_alias_counts n p k hp r h).2.ge)

end OddZetaFour.G46.Arithmetic

