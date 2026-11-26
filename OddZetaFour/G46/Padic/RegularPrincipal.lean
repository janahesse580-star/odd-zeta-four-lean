import OddZetaFour.G46.Padic.Basis
import OddZetaFour.G46.Padic.Zones
import OddZetaFour.G46.Identity.Taylor
import OddZetaSix.B40a.Padic.HighPrimeSplit

/-! Principal coefficients at poles with no other pole in the residue class. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

theorem numerator_integral (n : ℕ) (S : Subring ℚ) : PolyInSubring S (numerator n) := by
  unfold numerator
  apply polyInSubring_mul (polyInSubring_add polyInSubring_X (polyInSubring_C (natCast_mem S _)))
  apply polyInSubring_prod
  intro b _
  apply polyInSubring_mul
  · apply OddZetaSix.B40a.rising_integral
    have h : ((zeroStart b : ℚ) * n + 1) ∈ S :=
      S.add_mem (S.mul_mem (intCast_mem S _) (natCast_mem S _)) S.one_mem
    exact h
  · apply OddZetaSix.B40a.rising_integral
    have h : (2 * (center n : ℚ) - (zeroEnd b : ℚ) * n) ∈ S :=
      S.sub_mem (S.mul_mem (natCast_mem S 2) (natCast_mem S _))
        (S.mul_mem (natCast_mem S _) (natCast_mem S _))
    exact h

private theorem localQuotient_eq_b40a (A D : ℚ[X]) (j : ℕ) :
    localQuotient A D j = OddZetaSix.B40a.localQuotient A D j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [localQuotient.eq_def, OddZetaSix.B40a.localQuotient.eq_def]
    simp_rw [show ∀ i : Fin j, localQuotient A D i.val =
      OddZetaSix.B40a.localQuotient A D i.val from fun i => ih i.val i.isLt]

theorem regularCofactor_integral (n p k : ℕ) [Fact p.Prime] (hk : k ∈ kernelPoleSet n) :
    PolyInSubring (sixGateIntegralRing p) (taylor (-(k : ℚ)) (regularDenominator n k)) := by
  let S := sixGateIntegralRing p
  rw [regularDenominator_eq_erase n k hk]
  apply polyInSubring_taylor _ (S.neg_mem (natCast_mem S k))
  apply polyInSubring_prod
  intro a _
  exact polyInSubring_pow (polyInSubring_add polyInSubring_X (polyInSubring_C (natCast_mem S a))) _

theorem regularCofactor_inv_mem (n p k : ℕ) [Fact p.Prime] (hk : k ∈ kernelPoleSet n)
    (hsep : ∀ a ∈ (kernelPoleSet n).erase k, ¬ (p : ℤ) ∣ (a : ℤ)-k) :
    ((taylor (-(k : ℚ)) (regularDenominator n k)).coeff 0)⁻¹ ∈ sixGateIntegralRing p := by
  rw [regularDenominator_eq_erase n k hk, taylor_coeff_zero, eval_prod, ← Finset.prod_inv_distrib]
  apply (sixGateIntegralRing p).prod_mem
  intro a ha
  simp only [eval_pow,eval_add,eval_X,eval_C,← inv_pow]
  rw [add_comm,← sub_eq_add_neg]
  have hne : (a : ℤ)-k ≠ 0 := by have := (mem_erase.mp ha).1; omega
  have hv : padicValRat p (((a : ℤ)-k : ℤ) : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd (hsep a ha)]
    rfl
  have hnq : (((a : ℤ)-k : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hne
  exact (sixGateIntegralRing p).pow_mem
    (by simpa using sixGateIntegralRing_inv_of_unit p _ hnq hv) _

/-- At an isolated pole, every frozen Laurent coefficient with integral test
polynomials has the full normalization factor p^6 in the local ring. -/
theorem isolatedPrincipal_prime_pow_six (n k ℓ : ℕ) [hp : Fact (windowPrime n).Prime]
    (hk : k ∈ kernelPoleSet n)
    (hsep : ∀ a ∈ (kernelPoleSet n).erase k, ¬ (windowPrime n : ℤ) ∣ (a : ℤ)-k)
    (f g : ℚ[X]) (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g) :
    ∃ y : ℚ, y ∈ sixGateIntegralRing (windowPrime n) ∧
      localPrincipal n k ℓ f g = (windowPrime n : ℚ)^6*y := by
  let p := windowPrime n
  let S := sixGateIntegralRing p
  let κ := normalization n / (p : ℚ)^6
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hκ : κ ∈ S := by
    change 0 ≤ padicValRat p (normalization n / (p : ℚ)^6)
    rw [padicValRat.div (kernelNormalization_ne_zero n) (pow_ne_zero _ hp0),
      normalization_val hp.out, padicValRat.pow, padicValRat.self hp.out.one_lt]
    norm_num
  have heκ : normalization n = (p : ℚ)^6 * κ := by
    dsimp [κ]
    field_simp
  let A := C κ * numerator n * (f*g).comp (X+C (center n : ℚ))
  let D := taylor (-(k : ℚ)) (regularDenominator n k)
  have hA : PolyInSubring S A :=
    polyInSubring_mul (polyInSubring_mul (polyInSubring_C hκ) (numerator_integral n S))
      (polyInSubring_comp (polyInSubring_mul hf hg)
        (polyInSubring_add polyInSubring_X (polyInSubring_C (natCast_mem S _))))
  let j := poleOrder n k-ℓ
  refine ⟨localQuotient (taylor (-(k : ℚ)) A) D j, ?_, ?_⟩
  · rw [localQuotient_eq_b40a]
    exact OddZetaSix.B40a.localQuotient_mem (polyInSubring_taylor hA (S.neg_mem (natCast_mem S k)))
      (regularCofactor_integral n p k hk) (regularCofactor_inv_mem n p k hk hsep) j
  · have hN : C (normalization n) * numerator n * (f*g).comp (X+C (center n : ℚ)) =
        C ((p : ℚ)^6) * A := by rw [heκ,C_mul]; simp only [A,mul_assoc]
    unfold localPrincipal
    rw [hN,taylor_mul,taylor_C,localQuotient_C_mul]

end OddZetaFour.G46.Padic
