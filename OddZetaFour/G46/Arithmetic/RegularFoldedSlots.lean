import OddZetaFour.G46.Arithmetic.FoldedSlotBounds
import OddZetaFour.G46.Arithmetic.LargePrimeSupport

/-! The regular isolated support line on the actual affine G46 moment. -/

noncomputable section

open Finset Polynomial OddZetaSix OddZetaFour.G46.Padic

namespace OddZetaFour.G46.Arithmetic

private theorem valAtLeast_zero_of_integral (p : ℕ) [Fact p.Prime] {x : ℚ}
    (h : x ∈ sixGateIntegralRing p) : ValAtLeast p 0 x :=
  Or.inr h

theorem cofactorAliasMultiplicity_zero_of_separated (n p k : ℕ)
    (h : ∀ a ∈ (kernelPoleSet n).erase k, ¬ (p : ℤ) ∣ (a : ℤ)-k) :
    cofactorAliasMultiplicity n p k = 0 := by
  unfold cofactorAliasMultiplicity
  exact sum_eq_zero fun a ha => ite_eq_right (h a ha)

private theorem translated_squareJet_integral (n p k a : ℕ) [Fact p.Prime] (q : ℤ) :
    PolyInSubring (sixGateIntegralRing p) (foldSquareTranslate n k ((X-C (q : ℚ))^a)) := by
  let S := sixGateIntegralRing p
  rw [foldSquareTranslate_apply]
  apply polyInSubring_taylor _ (S.neg_mem (natCast_mem S k))
  apply polyInSubring_comp _ (polyInSubring_add polyInSubring_X (polyInSubring_C (natCast_mem S _)))
  apply polyInSubring_comp _ (polyInSubring_pow polyInSubring_X 2)
  exact polyInSubring_pow (polyInSubring_sub polyInSubring_X (polyInSubring_C (intCast_mem S q))) _

theorem principal_squareJet_regular_baseline (n p k ℓ a : ℕ) [Fact p.Prime]
    (hk : k ∈ kernelPoleSet n) (hsq : 46*n < p^2)
    (hsep : cofactorAliasMultiplicity n p k = 0) (q : ℤ) :
    ValAtLeast p (padicValRat p (normalization n))
      (localPrincipal n k ℓ (((X-C (q : ℚ))^a).comp (X^2)) 1) := by
  let β := padicValRat p (normalization n)
  let D := taylor (-(k : ℚ)) (regularDenominator n k)
  have hD : PolyWeighted p D 0 0 := by
    intro j
    simpa using valAtLeast_zero_of_integral p (regularCofactor_integral n p k hk j)
  have hdu : ValAtLeast p (-0) (D.coeff 0)⁻¹ := by
    right
    rw [padicValRat.inv, (cofactor_first_layer n p k hk hsq).1, hsep]
  have hA := (shifted_kernel_numerator_weighted n p (-(k : ℤ))).1
  simp only [Int.cast_neg, Int.cast_natCast] at hA
  have hF : PolyWeighted p (foldSquareTranslate n k ((X-C (q : ℚ))^a)) 0 0 := by
    intro j
    simpa using valAtLeast_zero_of_integral p (translated_squareJet_integral n p k a q j)
  have h := localQuotient_weighted p _ D _ _ 0 (polyWeighted_mul hA hF) hD hdu (poleOrder n k-ℓ)
  unfold localPrincipal
  rw [mul_one, taylor_mul, ← foldSquareTranslate_apply]
  simpa only [add_zero,mul_zero,zero_mul,sub_zero] using h

private theorem regularPoleMomentTerm_gauss (n p k ℓ : ℕ) [Fact p.Prime] (a : ℤ)
    (f g : ℚ[X]) (hF : ValAtLeast p a (localPrincipal n k ℓ f g))
    (hh : k-10*n-1 < p) :
    GaussAtLeast p (a : ℚ) (poleMomentTerm n f g k ℓ) := by
  have hc : ValAtLeast p a ((ℓ+3).choose 4 * localPrincipal n k ℓ f g) := by
    simpa only [zero_add] using valAtLeast_mul (valAtLeast_natCast p ((ℓ+3).choose 4)) hF
  have hterm := gaussAtLeast_C (σ := Fin 4) ((ratValAtLeast_intCast_iff).mpr hc)
  have hharm := valAtLeast_neg (valAtLeast_zero_of_integral p (lowerHarmonic_mem_of_lt p (ℓ+4) _ hh))
  have htail : GaussAtLeast p 0
      (zetaSymbol ℓ - MvPolynomial.C (lowerHarmonic (ℓ+4) (k-10*n-1))) := by
    unfold zetaSymbol
    rw [sub_eq_add_neg, ← map_neg]
    have hf := gaussAtLeast_affine (p := p) (σ := Fin 4) (a := 0)
      (fun i => if ℓ=3+2*i.val then 1 else 0)
      (by simpa using (ratValAtLeast_intCast_iff).mpr hharm)
      (fun i => by split_ifs <;> first
        | exact ratValAtLeast_zero _ _
        | exact Or.inr (by simp))
    simpa only [apply_ite,map_one,map_zero,ite_mul,one_mul,zero_mul,add_comm] using hf
  simpa only [poleMomentTerm,add_zero] using gaussAtLeast_mul hterm htail

/-- The actual regular pole class satisfies either the constant baseline,
or the affine support line when the latter is advantageous. -/
theorem squareMomentOn_gauss_regular (n p a : ℕ) [Fact p.Prime] (hsq : 46*n < p^2)
    (S : Finset ℕ) (hS : S ⊆ kernelPoleSet n) (q z m : ℤ)
    (hsep : ∀ k ∈ S, cofactorAliasMultiplicity n p k = 0)
    (hh : ∀ k ∈ S, k-10*n-1 < p)
    (hq : ∀ k ∈ S, (p : ℤ) ∣ ((center n : ℤ)-k)^2-q)
    (hz : ∀ k ∈ S, z ≤ numeratorAliasCount n p (-(k : ℤ)))
    (hm : ∀ k ∈ S, (poleOrder n k : ℤ) ≤ m) :
    let β := padicValRat p (normalization n)
    let F := squareMomentOn n S ((X-C (q : ℚ))^a)
    GaussAtLeast p (β : ℚ) F ∧
      GaussAtLeast p ((β+z-m+1+(a : ℤ) : ℤ) : ℚ) F := by
  dsimp only
  change GaussAtLeast p _ (∑ k ∈ S, ∑ ℓ ∈ Icc 1 (poleOrder n k),
    poleMomentTerm n ((((X : ℚ[X])-C (q : ℚ))^a).comp (X^2)) 1 k ℓ) ∧ GaussAtLeast p _
    (∑ k ∈ S, ∑ ℓ ∈ Icc 1 (poleOrder n k),
      poleMomentTerm n ((((X : ℚ[X])-C (q : ℚ))^a).comp (X^2)) 1 k ℓ)
  constructor
  · apply gaussAtLeast_sum
    intro k hk
    apply gaussAtLeast_sum
    intro ℓ _
    exact regularPoleMomentTerm_gauss n p k ℓ _ _ _
      (principal_squareJet_regular_baseline n p k ℓ a (hS hk) hsq (hsep k hk) q) (hh k hk)
  · apply gaussAtLeast_sum
    intro k hk
    apply gaussAtLeast_sum
    intro ℓ hℓ
    have hlocal := principal_squareJet_first_layer n p k ℓ a (hS hk)
      (mem_Icc.mp hℓ).2 hsq q z m (hq k hk) (hz k hk) (by simpa [hsep k hk] using hm k hk)
    have hℓ' : (1 : ℤ) ≤ ℓ := by exact_mod_cast (mem_Icc.mp hℓ).1
    exact regularPoleMomentTerm_gauss n p k ℓ _ _ _
      (valAtLeast_mono hlocal (by omega)) (hh k hk)

end OddZetaFour.G46.Arithmetic

