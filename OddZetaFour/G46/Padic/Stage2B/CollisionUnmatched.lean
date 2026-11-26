import OddZetaFour.G46.Padic.Stage2B.CollisionCombine
import OddZetaFour.G46.Padic.Stage2B.CollisionRawShape

/-! The raw signed harmonic multiplier is the finite Taylor sum of the
unmatched integer evaluations. -/

noncomputable section
open Finset Polynomial

namespace OddZetaFour.G46.Padic

theorem harmonicInverseSum_eq_nonzero_interval (p e : ℕ) (hp : 0 < p) (he : 0 < e) :
    harmonicInverseSum p e = ∑ j ∈ Icc 1 (p-1), ((j : ℚ)⁻¹)^e := by
  unfold harmonicInverseSum
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((j : ℚ)⁻¹)^e) p]
  have hs : range p = insert 0 (Icc 1 (p-1)) := by
    ext j; simp only [mem_range,mem_insert,mem_Icc]; omega
  rw [hs,sum_insert (by simp)]
  simp [Nat.ne_of_gt he]

theorem collisionUnmatchedRaw_eq_samples (p d : ℕ) (hp : 0 < p) (hd : d ≤ 10) :
    collisionUnmatchedRaw p d =
      ∑ k ∈ Icc 1 (p-1), C (2 : ℚ)*truncSeries d (localQuotient 1 ((X-C (k : ℚ))^5)) := by
  ext j
  have hraw : (collisionUnmatchedRaw p d).coeff j = if j < d then collisionUnmatchedCoeff p j else 0 := by
    simp only [collisionUnmatchedRaw, finsetSum_coeff, coeff_monomial]
    by_cases hj : j < d
    · rw [ite_eq_left hj,Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [hi]
      · intro hi
        exact (hi (mem_range.mpr hj)).elim
    · rw [ite_eq_right hj]
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ j := fun he => hj (he ▸ mem_range.mp hi)
      simp [hne]
  rw [hraw,finsetSum_coeff]
  simp only [coeff_C_mul,truncSeries_coeff]
  by_cases hj : j < d
  · rw [ite_eq_left hj]
    simp only [ite_eq_left hj]
    have hr (k : ℕ) (hk : k ∈ Icc 1 (p-1)) :
        2*localQuotient 1 ((X-C (k : ℚ))^5) j =
        -(2*((j+4).choose 4 : ℚ))*((k : ℚ)⁻¹)^(j+5) := by
      have hk0 : (k : ℚ) ≠ 0 := by have := (mem_Icc.mp hk).1; positivity
      have hh := finite_inverse_five_transfer (k : ℚ) 0 (j+1) hk0 (by omega) (by omega)
      have hpoly : (X+C ((0 : ℚ)-(k : ℚ))) = X-C (k : ℚ) := by
        rw [zero_sub,C_neg,sub_eq_add_neg]
      rw [hpoly,Nat.add_sub_cancel,sub_zero] at hh
      rw [hh]
      have hi : j+1+3 = j+4 := by omega
      rw [hi,show j+1+4=j+5 by omega,inv_pow]
      rw [div_eq_mul_inv]
      ring
    unfold collisionUnmatchedCoeff
    rw [harmonicInverseSum_eq_nonzero_interval p _ hp (by omega),← neg_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k hk => (hr k hk).symm)
  · simp [hj]

end OddZetaFour.G46.Padic
