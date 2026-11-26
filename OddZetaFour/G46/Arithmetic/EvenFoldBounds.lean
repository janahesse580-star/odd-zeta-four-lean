import OddZetaFour.G46.Arithmetic.EvenFoldJets
import OddZetaFour.G46.Arithmetic.WeightedShift
import OddZetaFour.G46.Arithmetic.SignedPrimeSums

/-! Signed Gauss valuation of the E-basis determinant from its actual folded blocks. -/

noncomputable section
open Finset Polynomial OddZetaSix

namespace OddZetaFour.G46.Arithmetic

private theorem twiceRadius_isUnit (p : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    (r : Fin (p/2+1)) (hr : r.val ≠ 0) : ¬(p : ℤ) ∣ 2*(r.val : ℤ) := by
  have hpr : p.Prime := Fact.out
  have hlt : r.val < p := by have := r.isLt; omega
  intro h
  have hd : p ∣ 2*r.val := Int.natCast_dvd_natCast.mp (by exact_mod_cast h)
  rcases hpr.dvd_mul.mp hd with h2 | h0
  · exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h2)
  · exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero hr) h0)

theorem evenFoldJetMatrixAt_weighted (n p : ℕ) [Fact p.Prime] (hp : 0 < p) (hp2 : 2 < p)
    (hn : 140*n ≤ p^2) (shifts : Fin (p/2+1) → ℤ)
    (hshifts : ∀ r, (p : ℤ) ∣ shifts r-(r.val : ℤ)^2)
    (i : Fin (fourRank n)) (a : FoldedSlot n p hp) :
    RatValAtLeast p (-min (evenFoldSlotDegree n p hp a : ℚ) ((2*i.val/p : ℕ) : ℚ))
      (evenFoldJetMatrixAt n p hp shifts i a) := by
  have hi : 2*i.val < p^2 := by have := i.isLt; unfold fourRank at this; omega
  let B := fiberModulusRat n p hp a.1
  let A := B40a.inSquareBasis i
  let x : ℤ := a.1.val
  let z := shifts a.1
  have hw : PolyWeighted p (taylor (z : ℚ) B) (B.natDegree : ℤ) 1 :=
    fiberModulus_taylor_weighted n p hp a.1 z (hshifts a.1)
  have hB : B.Monic := fiberModulusRat_monic n p hp a.1
  change RatValAtLeast p _ ((taylor (z : ℚ) (A %ₘ B)).coeff a.2.val)
  unfold evenFoldSlotDegree
  split_ifs with hz
  · have hrow : 2*i.val/p ≤ 140*n/p := by
      apply Nat.div_le_div_right
      have := i.isLt
      unfold fourRank at this
      omega
    rw [min_eq_right (by exact_mod_cast hrow), ← Int.cast_natCast, ← Int.cast_neg]
    apply ratValAtLeast_intCast_iff.mpr
    have hA₀ : PolyWeighted p A (-((2*i.val/p : ℕ) : ℤ)) 0 := by
      intro j
      simpa only [zero_mul, sub_zero, A] using valAtLeast_squareBasis_center p i.val hi j
    have hAt := polyWeighted_taylor_int p A z _ hA₀
    have hBt : (taylor (z : ℚ) B).Monic := by
      rw [Monic.def, leadingCoeff_taylor]
      exact hB
    have hB₀ : PolyWeighted p (taylor (z : ℚ) B) (0*((taylor (z : ℚ) B).natDegree : ℤ)) 0 := by
      intro j
      by_cases hj : B.natDegree < j
      · rw [coeff_eq_zero_of_natDegree_lt (by simpa only [natDegree_taylor] using hj)]
        exact valAtLeast_zero _ _
      · apply valAtLeast_mono (hw j)
        simp only [zero_mul, sub_zero, one_mul]
        exact sub_nonneg.mpr (by exact_mod_cast Nat.le_of_not_gt hj)
    rw [taylor_modByMonic_eq _ _ _ hB]
    simpa only [zero_mul, sub_zero] using
      polyWeighted_modByMonic p _ _ hBt _ 0 hAt hB₀ a.2.val
  · have hA : ∀ j : ℕ, ValAtLeast p (-min (j : ℤ) ((2*i.val/p : ℕ) : ℤ))
        ((taylor (z : ℚ) A).coeff j) := by
      intro j
      have h := valAtLeast_taylor_shift_min p (2*i.val/p)
        (taylor ((x^2 : ℤ) : ℚ) A) (z-x^2) (hshifts a.1)
        (valAtLeast_squareBasis_taylor_unit p i.val hi x (twiceRadius_isUnit p hp2 a.1 hz)) j
      rwa [taylor_taylor, ← Int.cast_add, sub_add_cancel] at h
    simpa only [Int.cast_neg, Int.cast_min, Int.cast_natCast] using
      (ratValAtLeast_intCast_iff.mpr
        (valAtLeast_taylor_remainder_min p (2*i.val/p) (z : ℚ) A B hB hA hw a.2.val))

theorem Hpoly_gauss_of_signedFoldedBlocksAt (n p q : ℕ) [Fact p.Prime]
    (hp : 0 < p) (hp2 : 2 < p) (hn : 140*n ≤ p^2)
    (shifts : Fin (p/2+1) → ℤ) (hshifts : ∀ r, (p : ℤ) ∣ shifts r-(r.val : ℤ)^2)
    (s : FoldedSlot n p hp → ℚ) (cutoff : ℚ)
    (hW : ∀ (r : Fin (p / 2 + 1)) (a b : Fin (fiberDegree n p hp r)),
      GaussAtLeast p ((s ⟨r,a⟩ + s ⟨r,b⟩) / 2) (foldedMomentBlockAt n p hp shifts r a b)) :
    GaussAtLeast p ((fourRank n : ℚ) * cutoff -
      (∑ u, max 0 (cutoff - (s u - 2 * min (evenFoldSlotDegree n p hp u : ℚ) q))) -
      2 * ∑ i : Fin (fourRank n), max 0 (((2*i.val/p : ℕ) : ℚ) - q)) (Hpoly n).det := by
  classical
  let m := Fintype.card (FoldedSlot n p hp)
  let e : Fin m ≃ FoldedSlot n p hp := (Fintype.equivFin _).symm
  let Y₀ := evenFoldJetMatrixAt n p hp shifts
  let W₀ := Matrix.blockDiagonal' (foldedMomentBlockAt n p hp shifts)
  let Y := Y₀.submatrix id e
  let W := W₀.submatrix e e
  let t := s ∘ e
  let a : Fin m → ℚ := fun j => (evenFoldSlotDegree n p hp (e j) : ℚ)
  let k : Fin (fourRank n) → ℚ := fun i => ((2*i.val/p : ℕ) : ℚ)
  have hEq : Hpoly n = Y.map MvPolynomial.C * W * (Y.map MvPolynomial.C).transpose := by
    change Hpoly n = ((Y₀.map MvPolynomial.C).submatrix id e) * (W₀.submatrix e e) *
      ((Y₀.map MvPolynomial.C).transpose.submatrix e id)
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]
    exact Hpoly_eq_evenFoldJet_mul_blockDiagonalAt n p hp shifts
  have hblock (u v : FoldedSlot n p hp) :
      GaussAtLeast p ((s u + s v) / 2) (W₀ u v) := by
    obtain ⟨r,a⟩ := u
    obtain ⟨r',b⟩ := v
    by_cases h : r = r'
    · subst r'
      simpa only [W₀, Matrix.blockDiagonal'_apply_eq] using hW r a b
    · simp only [W₀, Matrix.blockDiagonal'_apply_ne (foldedMomentBlockAt n p hp shifts) a b h]
      exact gaussAtLeast_zero _ _
  have hY (i : Fin (fourRank n)) (j : Fin m) : RatValAtLeast p (-min (a j) (k i)) (Y i j) :=
    evenFoldJetMatrixAt_weighted n p hp hp2 hn shifts hshifts i (e j)
  have h := gaussAtLeast_signedCauchyBinet_folded Y W t a k (q : ℚ) cutoff
    (fun i j => hblock (e i) (e j)) hY
  rw [← hEq] at h
  have he : (∑ j : Fin m, max 0 (cutoff - (t j - 2 * min (a j) q))) =
      ∑ u : FoldedSlot n p hp, max 0 (cutoff - (s u - 2 * min (evenFoldSlotDegree n p hp u : ℚ) q)) :=
    Equiv.sum_comp e (fun u => max 0 (cutoff - (s u - 2 * min (evenFoldSlotDegree n p hp u : ℚ) q)))
  rw [he] at h
  exact h

theorem signedPrimeExponent_le_of_Hpoly_gauss (n p : ℕ) [Fact p.Prime] (B : ℚ)
    (hB : 0 ≤ B) (h : GaussAtLeast p (-B) (Hpoly n).det) :
    signedPrimeExponent n p ≤ (B : ℝ) := by
  have h0 : ⌈-B⌉ ≤ 0 := Int.ceil_le.mpr (by simpa using neg_nonpos.mpr hB)
  have hval := content_padicValRat_ge_of_coeff n p ⌈-B⌉ h0
    (fun m => (or_congr_right Int.ceil_le.symm).mp (h m))
  have he : -B ≤ (padicValRat p (content n) : ℚ) :=
    (Int.le_ceil _).trans (by exact_mod_cast hval)
  unfold signedPrimeExponent
  have hv : -(padicValRat p (content n) : ℚ) ≤ B := by linarith only [he]
  exact_mod_cast hv

end OddZetaFour.G46.Arithmetic

