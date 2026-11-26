import OddZetaFour.G46.Arithmetic.Content
import OddZetaFour.G46.Arithmetic.FoldedFactorization

/-! Specialization of the signed coefficient bound to the actual folded G46 matrix. -/

noncomputable section

open Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

/-- A simultaneous local floor on each block gives a threshold floor for the
actual power-basis determinant over the four-variable polynomial ring. -/
theorem Hpow_gaussAtLeast_of_foldedBlocksAt (n p : ℕ) [Fact p.Prime]
    (hp : 0 < p) (shifts : Fin (p / 2 + 1) → ℤ)
    (s : FoldedSlot n p hp → ℚ) (cutoff : ℚ)
    (hW : ∀ (r : Fin (p / 2 + 1)) (a b : Fin (fiberDegree n p hp r)),
      GaussAtLeast p ((s ⟨r,a⟩ + s ⟨r,b⟩) / 2) (foldedMomentBlockAt n p hp shifts r a b)) :
    GaussAtLeast p ((fourRank n : ℚ) * cutoff - ∑ u, max 0 (cutoff - s u)) (Hpow n).det := by
  classical
  let m := Fintype.card (FoldedSlot n p hp)
  let e : Fin m ≃ FoldedSlot n p hp := (Fintype.equivFin _).symm
  let Y₀ := foldJetMatrixAt n p hp shifts
  let W₀ := Matrix.blockDiagonal' (foldedMomentBlockAt n p hp shifts)
  let Y := Y₀.submatrix id e
  let W := W₀.submatrix e e
  let t := s ∘ e
  have hEq : Hpow n = Y.map MvPolynomial.C * W * (Y.map MvPolynomial.C).transpose := by
    change Hpow n = ((Y₀.map MvPolynomial.C).submatrix id e) * (W₀.submatrix e e) *
      ((Y₀.map MvPolynomial.C).transpose.submatrix e id)
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    exact Hpow_eq_foldJet_mul_blockDiagonalAt n p hp shifts
  have hblock (u v : FoldedSlot n p hp) :
      GaussAtLeast p ((s u + s v) / 2) (W₀ u v) := by
    obtain ⟨r,a⟩ := u
    obtain ⟨r',b⟩ := v
    by_cases h : r = r'
    · subst r'
      simpa only [W₀, Matrix.blockDiagonal'_apply_eq] using hW r a b
    · simp only [W₀, Matrix.blockDiagonal'_apply_ne (foldedMomentBlockAt n p hp shifts) a b h]
      exact gaussAtLeast_zero _ _
  have hY (i : Fin (fourRank n)) (j : Fin m) : RatValAtLeast p 0 (Y i j) :=
    foldJetMatrixAt_integral n p hp shifts i (e j)
  have hbound (I : Finset (Fin m)) (hI : I.card = fourRank n) :
      (fourRank n : ℚ) * cutoff - (∑ j, max 0 (cutoff - t j)) ≤ ∑ j ∈ I, t j := by
    simpa only [hI] using threshold_le_slotSum I t cutoff
  have hs := gaussAtLeast_signedCauchyBinet Y W t _ (fun i j => hblock (e i) (e j)) hY hbound
  rw [← hEq] at hs
  have ht : (∑ j : Fin m, max 0 (cutoff - t j)) = ∑ u, max 0 (cutoff - s u) :=
    Equiv.sum_comp e (fun u => max 0 (cutoff - s u))
  rw [ht] at hs
  exact hs

/-- Restoring the exact factorial-basis factor transports a rational
coefficient floor to the content of the actual G46 determinant. -/
theorem content_ratVal_ge_of_Hpow (n p : ℕ) [Fact p.Prime] {k : ℚ}
    (hk : GaussAtLeast p k (Hpow n).det) (hdet : (Hpoly n).det ≠ 0) :
    (padicValRat p (basisFactor n) : ℚ) + k ≤ (padicValRat p (content n) : ℚ) := by
  let b : ℚ := (padicValRat p (basisFactor n) : ℚ) + k
  have hf : RatValAtLeast p (padicValRat p (basisFactor n) : ℚ) (basisFactor n) := Or.inr le_rfl
  have hh := gaussAtLeast_mul (gaussAtLeast_C hf) hk
  rw [← Hpoly_det_eq_basisFactor_mul] at hh
  change b ≤ (padicValRat p (content n) : ℚ)
  refine Int.ceil_le.mp ?_
  apply (content_padicValRat_ge_iff n p ⌈b⌉ hdet).2
  intro m
  exact (or_congr_right Int.ceil_le.symm).mp (hh m)

/-- At a zero determinant the content is defined to be one. The floor
truncated at zero is therefore available without a nonvanishing premise. -/
theorem content_ratVal_ge_of_Hpow_min_zero (n p : ℕ) [Fact p.Prime] {k : ℚ}
    (hk : GaussAtLeast p k (Hpow n).det) :
    min 0 ((padicValRat p (basisFactor n) : ℚ) + k) ≤ (padicValRat p (content n) : ℚ) := by
  by_cases hdet : (Hpoly n).det = 0
  · simp [content, hdet]
  · exact (min_le_right _ _).trans (content_ratVal_ge_of_Hpow n p hk hdet)

end OddZetaFour.G46.Arithmetic

