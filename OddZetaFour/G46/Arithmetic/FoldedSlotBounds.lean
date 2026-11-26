import OddZetaFour.G46.Arithmetic.FoldedFactorization
import OddZetaFour.G46.Arithmetic.CofactorWeights
import OddZetaFour.G46.Arithmetic.SignedCauchyBinet

/-! A coefficientwise lower bound for the actual folded moment block from
its numerator and cofactor alias counts. -/

noncomputable section

open Finset Polynomial OddZetaSix OddZetaFour.G46.Padic

namespace OddZetaFour.G46.Arithmetic

private theorem squareJet_base_weighted (p : ℕ) [Fact p.Prime] (x q : ℤ)
    (hq : (p : ℤ) ∣ x^2-q) :
    PolyWeighted p (((X : ℚ[X])+C (x : ℚ))^2-C (q : ℚ)) 1 1 := by
  have he : ((X : ℚ[X])+C (x : ℚ))^2-C (q : ℚ) =
      X^2+C ((2*x : ℤ) : ℚ)*X+C ((x^2-q : ℤ) : ℚ) := by
    push_cast
    simp only [map_mul, map_pow, map_sub, map_ofNat]
    ring
  have hconstant : ValAtLeast p 1 (((x^2-q : ℤ) : ℚ)) := by
    by_cases hne : x^2-q = 0
    · rw [hne, Int.cast_zero]
      exact valAtLeast_zero _ _
    · right
      rw [padicValRat.of_int, padicValInt]
      have h := one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hne)
        (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hq))
      exact_mod_cast h
  rw [he]
  intro j
  rcases j with _ | j
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_zero, coeff_C_zero, mul_zero,
      add_zero, zero_add, Nat.cast_zero, mul_zero, sub_zero, show (0 : ℕ) ≠ 2 by decide, ite_false, zero_add]
    exact hconstant
  rcases j with _ | j
  · simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X_one, coeff_C,
      show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide, ite_false, mul_one,
      add_zero, zero_add, Nat.cast_one, mul_one, sub_self]
    exact valAtLeast_intCast p (2*x)
  rcases j with _ | j
  · have heq : (X^2+C ((2*x : ℤ) : ℚ)*X+C ((x^2-q : ℤ) : ℚ)).coeff 2 = 1 := by
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    rw [show (0+1+1 : ℕ) = 2 by decide, heq]
    exact valAtLeast_mono (valAtLeast_one p) (by norm_num)
  · have heq : (X^2+C ((2*x : ℤ) : ℚ)*X+C ((x^2-q : ℤ) : ℚ)).coeff (j+3) = 0 := by
      have h0 : j+3 ≠ 0 := by omega
      have h1 : 1 ≠ j+3 := by omega
      have h2 : 2 ≠ j+3 := by omega
      simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C,
        h0, h1, h2, Ne.symm h1, Ne.symm h2, ite_false, mul_zero, add_zero]
    change ValAtLeast p (1-1*((j+3 : ℕ) : ℤ)) _
    rw [heq]
    exact valAtLeast_zero _ _

theorem squareJet_weighted (p a : ℕ) [Fact p.Prime] (x q : ℤ)
    (hq : (p : ℤ) ∣ x^2-q) :
    PolyWeighted p ((((X : ℚ[X])+C (x : ℚ))^2-C (q : ℚ))^a) (a : ℤ) 1 := by
  induction a with
  | zero => simpa using polyWeighted_one p 1
  | succ a ih =>
    rw [pow_succ, Nat.cast_succ]
    exact polyWeighted_mul ih (squareJet_base_weighted p x q hq)

theorem translated_squareJet_weighted (n p k a : ℕ) [Fact p.Prime] (q : ℤ)
    (hq : (p : ℤ) ∣ ((center n : ℤ)-k)^2-q) :
    PolyWeighted p (foldSquareTranslate n k ((X-C (q : ℚ))^a)) (a : ℤ) 1 := by
  rw [map_pow]
  have h : foldSquareTranslate n k (X-C (q : ℚ)) =
      ((X : ℚ[X])+C (((center n : ℤ)-k : ℤ) : ℚ))^2-C (q : ℚ) := by
    rw [foldSquareTranslate_apply]
    simp only [sub_comp, X_comp, C_comp, pow_comp, map_sub, taylor_pow,
      map_add, taylor_X, taylor_C, Int.cast_sub, Int.cast_natCast]
    rw [add_assoc, ← C_add, neg_add_eq_sub]
    simp only [map_sub]
  rw [h]
  exact squareJet_weighted p a _ q hq

theorem lowerHarmonic_first_layer (p d m : ℕ) [Fact p.Prime] (hm : m < p^2) :
    ValAtLeast p (-(d : ℤ)) (lowerHarmonic d m) := by
  unfold lowerHarmonic
  apply valAtLeast_sum
  intro j hj
  have hj' := mem_Icc.mp hj
  have hjpos : 0 < j := by omega
  have hv : padicValNat p j < 2 := by
    by_contra! h
    have hdiv := (padicValNat_dvd_iff_le (ne_of_gt hjpos)).mpr h
    exact (not_le_of_gt (lt_of_le_of_lt hj'.2 hm)) (Nat.le_of_dvd hjpos hdiv)
  right
  rw [one_div, padicValRat.inv, padicValRat.pow, padicValRat.of_nat]
  have hmul := mul_le_mul_of_nonneg_left
    (show (padicValNat p j : ℤ) ≤ 1 by exact_mod_cast (show padicValNat p j ≤ 1 by omega))
    (show (0 : ℤ) ≤ d by positivity)
  omega

/-- The actual local principal coefficient tested against a shifted square jet. -/
theorem principal_squareJet_first_layer (n p k ℓ a : ℕ) [Fact p.Prime]
    (hk : k ∈ kernelPoleSet n) (hℓ : ℓ ≤ poleOrder n k) (hsq : 46*n < p^2)
    (q z M : ℤ) (hq : (p : ℤ) ∣ ((center n : ℤ)-k)^2-q)
    (hz : z ≤ numeratorAliasCount n p (-(k : ℤ)))
    (hM : cofactorAliasMultiplicity n p k + (poleOrder n k : ℤ) ≤ M) :
    ValAtLeast p (padicValRat p (normalization n)+z-M+(ℓ : ℤ)+(a : ℤ))
      (localPrincipal n k ℓ (((X-C (q : ℚ))^a).comp (X^2)) 1) := by
  obtain ⟨hd, hD⟩ := cofactor_first_layer n p k hk hsq
  have hA := (shifted_kernel_numerator_weighted n p (-(k : ℤ))).2
  simp only [Int.cast_neg, Int.cast_natCast] at hA
  have hInv : ValAtLeast p (-cofactorAliasMultiplicity n p k)
      ((taylor (-(k : ℚ)) (regularDenominator n k)).coeff 0)⁻¹ := by
    right
    rw [padicValRat.inv, hd]
  have hcoef := localQuotient_weighted p _ _ _ _ 1 (polyWeighted_mul hA
      (translated_squareJet_weighted n p k a q hq)) hD hInv (poleOrder n k-ℓ)
  unfold localPrincipal
  rw [mul_one, taylor_mul, ← foldSquareTranslate_apply]
  have hsub : ((poleOrder n k-ℓ : ℕ) : ℤ) = (poleOrder n k : ℤ)-ℓ := Nat.cast_sub hℓ
  rw [one_mul, hsub] at hcoef
  exact valAtLeast_mono hcoef (by omega)

/-- An actual square moment has the signed diagonal floor simultaneously
for its constant and all four zeta coordinates. -/
theorem squareMomentOn_gauss_diagonal (n p a : ℕ) [Fact p.Prime] (hsq : 54*n < p^2)
    (S : Finset ℕ) (hS : S ⊆ kernelPoleSet n) (q z M : ℤ)
    (hq : ∀ k ∈ S, (p : ℤ) ∣ ((center n : ℤ)-k)^2-q)
    (hz : ∀ k ∈ S, z ≤ numeratorAliasCount n p (-(k : ℤ)))
    (hM : ∀ k ∈ S, cofactorAliasMultiplicity n p k + (poleOrder n k : ℤ) ≤ M) :
    GaussAtLeast p ((padicValRat p (normalization n)+z-M-4+(a : ℤ) : ℤ) : ℚ)
      (squareMomentOn n S ((X-C (q : ℚ))^a)) := by
  change GaussAtLeast p _ (∑ k ∈ S, ∑ ℓ ∈ Icc 1 (poleOrder n k),
    poleMomentTerm n ((((X : ℚ[X])-C (q : ℚ))^a).comp (X^2)) 1 k ℓ)
  apply gaussAtLeast_sum
  intro k hk
  apply gaussAtLeast_sum
  intro ℓ hℓ
  have hkb := kernel_pole_address_bounds n k (hS hk)
  have hc := principal_squareJet_first_layer n p k ℓ a (hS hk) (mem_Icc.mp hℓ).2
    (by omega) q z M (hq k hk) (hz k hk) (hM k hk)
  have hc' := valAtLeast_mul (valAtLeast_natCast p ((ℓ+3).choose 4)) hc
  have hterm := gaussAtLeast_C (σ := Fin 4) ((ratValAtLeast_intCast_iff).mpr hc')
  have hh := valAtLeast_neg (lowerHarmonic_first_layer p (ℓ+4) (k-10*n-1) (by omega))
  have htail : GaussAtLeast p ((-((ℓ : ℤ)+4) : ℤ) : ℚ)
      (zetaSymbol ℓ - MvPolynomial.C (lowerHarmonic (ℓ+4) (k-10*n-1))) := by
    unfold zetaSymbol
    rw [sub_eq_add_neg, ← map_neg]
    have hf := gaussAtLeast_affine (p := p) (σ := Fin 4)
      (fun i => if ℓ = 3+2*i.val then 1 else 0) ((ratValAtLeast_intCast_iff).mpr hh)
      (fun i => by
        split_ifs
        · exact (ratValAtLeast_intCast_iff (a := -((ℓ : ℤ)+4))).mpr
            (valAtLeast_mono (valAtLeast_one p) (by omega))
        · exact ratValAtLeast_zero _ _)
    simpa only [apply_ite, map_one, map_zero, ite_mul, one_mul, zero_mul, Nat.cast_add,
      Nat.cast_ofNat, add_comm] using hf
  unfold poleMomentTerm
  convert gaussAtLeast_mul hterm htail using 1
  push_cast
  ring

end OddZetaFour.G46.Arithmetic

