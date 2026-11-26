import OddZetaFour.G46.Arithmetic.LocalBounds
import OddZetaFour.G46.Arithmetic.KernelWeights

/-! Explicitly weighted Laurent coefficients of an isolated pole of the G46 kernel. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

def isolatedLaurent (n k j : ℕ) : ℚ :=
  localQuotient (taylor (-(k : ℚ)) (C (normalization n)*numerator n))
    (taylor (-(k : ℚ)) (regularDenominator n k)) j

/-- The all-prime isolated Laurent bounds, before any asymptotic
rounding of the number of numerator aliases. -/
theorem isolated_laurent_weighted (n p k : ℕ) [Fact p.Prime] (hk : k ∈ kernelPoleSet n)
    (hsep : ∀ a ∈ (kernelPoleSet n).erase k, ¬ (p : ℤ) ∣ (a : ℤ)-k) (j : ℕ) :
    let β := padicValRat p (normalization n)
    let z := (numeratorAliasCount n p (-(k : ℤ)) : ℤ)
    ValAtLeast p β (isolatedLaurent n k j) ∧
      ValAtLeast p (β+z-(j : ℤ)) (isolatedLaurent n k j) := by
  let β := padicValRat p (normalization n)
  let A := taylor (-(k : ℚ)) (C (normalization n)*numerator n)
  let D := taylor (-(k : ℚ)) (regularDenominator n k)
  let z := (numeratorAliasCount n p (-(k : ℤ)) : ℤ)
  obtain ⟨hA₀,hA₁⟩ : PolyWeighted p A β 0 ∧ PolyWeighted p A (β+z) 1 := by
    simpa only [A, β, z, Int.cast_neg, Int.cast_natCast] using
      (shifted_kernel_numerator_weighted n p (-(k : ℤ)))
  have hD₀ : PolyWeighted p D 0 0 := by
    intro j
    simp only [zero_mul, sub_zero]
    exact Or.inr ((sixGateIntegralRing_mem_iff p _).mp
      (Padic.regularCofactor_integral n p k hk j))
  have hD₁ : PolyWeighted p D 0 1 := by
    intro j
    apply valAtLeast_mono (hD₀ j)
    simp
  have hDinv : ValAtLeast p 0 (D.coeff 0)⁻¹ := Or.inr
    ((sixGateIntegralRing_mem_iff p _).mp (Padic.regularCofactor_inv_mem n p k hk hsep))
  change ValAtLeast p β (localQuotient A D j) ∧
    ValAtLeast p (β+z-(j : ℤ)) (localQuotient A D j)
  have h₀ := localQuotient_weighted p A D β 0 0 hA₀ hD₀ (by simpa using hDinv) j
  have h₁ := localQuotient_weighted p A D (β+z) 0 1 hA₁ hD₁ (by simpa using hDinv) j
  simpa only [sub_zero, zero_mul, one_mul] using And.intro h₀ h₁

private theorem centered_test_taylor (n k a b : ℕ) :
    taylor (-(k : ℚ)) ((((X-C ((center n : ℚ)-k))^a)*((X-C ((center n : ℚ)-k))^b)).comp
      (X+C (center n : ℚ))) = X^(a+b) := by
  simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp]
  have h : (X+C (center n : ℚ)) - C ((center n : ℚ)-k) = X+C (k : ℚ) := by
    rw [add_sub_assoc, ← map_sub]
    congr 1
    ring
  rw [h, ← pow_add, taylor_pow, taylor_at_negative_linear]

theorem isolated_principal_centered_monomials (n k ℓ a b : ℕ) (hk : k ∈ kernelPoleSet n) :
    localPrincipal n k ℓ ((X-C ((center n : ℚ)-k))^a)
      ((X-C ((center n : ℚ)-k))^b) =
      if a+b ≤ poleOrder n k-ℓ then isolatedLaurent n k (poleOrder n k-ℓ-(a+b)) else 0 := by
  let A := taylor (-(k : ℚ)) (C (normalization n)*numerator n)
  let D := taylor (-(k : ℚ)) (regularDenominator n k)
  have hD : D.coeff 0 ≠ 0 := by
    dsimp [D]
    rw [regularDenominator_eq_erase n k hk]
    exact kernelLocalCofactor_ne_zero_coeff n k
  unfold localPrincipal
  rw [taylor_mul, centered_test_taylor]
  change localQuotient (A*X^(a+b)) D (poleOrder n k-ℓ) = _
  rw [mul_comm A, Padic.localQuotient_X_pow A D hD]
  rfl

/-- The regular support line applied to the actual G46 principal coefficients
in the basis of monomials centered at this pole. -/
theorem isolated_principal_sum_slot_bound (n p k a b : ℕ) [Fact p.Prime]
    (hk : k ∈ kernelPoleSet n)
    (hsep : ∀ c ∈ (kernelPoleSet n).erase k, ¬ (p : ℤ) ∣ (c : ℤ)-k)
    (w : ℕ → ℚ) (hw : ∀ ℓ, ValAtLeast p 0 (w ℓ)) :
    let β := padicValRat p (normalization n)
    let z := (numeratorAliasCount n p (-(k : ℤ)) : ℤ)
    let s := regularIsolatedSlot (poleOrder n k)
    DoubledValAtLeast p (s a β z+s b β z)
      (∑ ℓ ∈ Icc 1 (poleOrder n k), w ℓ *
        localPrincipal n k ℓ ((X-C ((center n : ℚ)-k))^a)
          ((X-C ((center n : ℚ)-k))^b)) := by
  dsimp only
  have he : (∑ ℓ ∈ Icc 1 (poleOrder n k), w ℓ *
      localPrincipal n k ℓ ((X-C ((center n : ℚ)-k))^a)
        ((X-C ((center n : ℚ)-k))^b)) =
      regularIsolatedWeight (poleOrder n k) a b (isolatedLaurent n k) w := by
    unfold regularIsolatedWeight
    symm
    calc
      _ = ∑ ℓ ∈ Icc 1 (poleOrder n k-(a+b)), w ℓ *
          localPrincipal n k ℓ ((X-C ((center n : ℚ)-k))^a)
            ((X-C ((center n : ℚ)-k))^b) := by
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        have hh := (mem_Icc.mp hℓ).2
        have hpos := (mem_Icc.mp hℓ).1
        rw [isolated_principal_centered_monomials n k ℓ a b hk, ite_eq_left (by omega)]
        congr 2 <;> omega
      _ = _ := by
        apply Finset.sum_subset
        · intro ℓ hℓ
          exact mem_Icc.mpr ⟨(mem_Icc.mp hℓ).1, by have := (mem_Icc.mp hℓ).2; omega⟩
        · intro ℓ hℓ hn
          rw [isolated_principal_centered_monomials n k ℓ a b hk, ite_eq_right (by
            have h1 := (mem_Icc.mp hℓ).1
            have h2 := (mem_Icc.mp hℓ).2
            by_contra! h
            exact hn (mem_Icc.mpr ⟨h1, by omega⟩)), mul_zero]
  rw [he]
  exact regular_isolated_slot_bound p _ a b _ _ _ w
    (fun j => (isolated_laurent_weighted n p k hk hsep j).1)
    (fun j => (isolated_laurent_weighted n p k hk hsep j).2) hw

end OddZetaFour.G46.Arithmetic
