import OddZetaFour.G46.Arithmetic.Content
import OddZetaFour.G46.Arithmetic.SignedCauchyBinet
import OddZetaFour.G46.Padic.Stage2B.PairHarmonic
import OddZetaFour.G46.Padic.RegularPrincipal

/-! Finite support of the actual G46 denominator primes. -/

noncomputable section

open Finset Polynomial OddZetaSix

namespace OddZetaFour.G46.Arithmetic

private theorem inv_mem_of_nat_val_zero (p k : ℕ) [Fact p.Prime]
    (hk : 0 < k) (hv : padicValRat p (k : ℚ) = 0) :
    (k : ℚ)⁻¹ ∈ sixGateIntegralRing p :=
  sixGateIntegralRing_inv_of_unit p _ (by exact_mod_cast hk.ne') hv

private theorem inv_nat_mem_of_lt (p k : ℕ) [Fact p.Prime] (hk : 0 < k) (hkp : k < p) :
    (k : ℚ)⁻¹ ∈ sixGateIntegralRing p := by
  apply inv_mem_of_nat_val_zero p k hk
  have hval : padicValNat p k = 0 :=
    padicValNat.eq_zero_of_not_dvd (fun hd => (not_le_of_gt hkp) (Nat.le_of_dvd hk hd))
  simp only [← padicValRat_of_nat, hval, Nat.cast_zero]

private theorem inv_factorial_mem_of_lt (p k : ℕ) [Fact p.Prime] (hkp : k < p) :
    (k.factorial : ℚ)⁻¹ ∈ sixGateIntegralRing p := by
  exact inv_mem_of_nat_val_zero p k.factorial (Nat.factorial_pos k)
    (six_factorial_padicValRat_zero k p Fact.out hkp)

private theorem zeroLength_le (b : Fin 5) : zeroLength b ≤ 16 := by
  fin_cases b <;> decide +kernel

private theorem normalization_mem_large (n p : ℕ) [Fact p.Prime] (hp : 54*n < p) :
    normalization n ∈ sixGateIntegralRing p := by
  let S := sixGateIntegralRing p
  unfold normalization
  rw [div_eq_mul_inv, ← Finset.prod_inv_distrib]
  apply S.mul_mem
  · exact S.mul_mem (natCast_mem S 2) (S.prod_mem fun b _ => natCast_mem S _)
  · apply S.prod_mem
    intro b _
    rw [← inv_pow]
    have hlen := Nat.mul_le_mul_right n (zeroLength_le b)
    exact S.pow_mem (inv_factorial_mem_of_lt p (zeroLength b*n) (by omega)) _

private theorem regularCofactor_inv_mem_large (n p k : ℕ) [Fact p.Prime]
    (h : 54*n < p) (hk : k ∈ kernelPoleSet n) :
    ((taylor (-(k : ℚ)) (regularDenominator n k)).coeff 0)⁻¹ ∈ sixGateIntegralRing p := by
  apply Padic.regularCofactor_inv_mem n p k hk
  intro a ha hd
  have hne : (a : ℤ)-k ≠ 0 := by
    have := (mem_erase.mp ha).1
    omega
  have ha' := kernel_pole_address_bounds n a (mem_erase.mp ha).2
  have hk' := kernel_pole_address_bounds n k hk
  have hlt : ((a : ℤ)-k).natAbs < p := by omega
  have hd' : p ∣ ((a : ℤ)-k).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd')

theorem principal_mem_of_large_prime (n p k ℓ : ℕ) [Fact p.Prime]
    (hp : 54*n < p) (hk : k ∈ kernelPoleSet n)
    (f g : ℚ[X]) (hf : PolyInSubring (sixGateIntegralRing p) f)
    (hg : PolyInSubring (sixGateIntegralRing p) g) :
    localPrincipal n k ℓ f g ∈ sixGateIntegralRing p := by
  let S := sixGateIntegralRing p
  unfold localPrincipal
  apply Padic.localQuotient_integral _ (Padic.regularCofactor_integral n p k hk)
    (regularCofactor_inv_mem_large n p k hp hk)
  apply polyInSubring_taylor _ (S.neg_mem (natCast_mem S k))
  exact polyInSubring_mul
    (polyInSubring_mul (polyInSubring_C (normalization_mem_large n p hp))
      (Padic.numerator_integral n S))
    (polyInSubring_comp (polyInSubring_mul hf hg)
      (polyInSubring_add polyInSubring_X (polyInSubring_C (natCast_mem S _))))

theorem lowerHarmonic_mem_of_lt (p d k : ℕ) [Fact p.Prime] (h : k < p) :
    lowerHarmonic d k ∈ sixGateIntegralRing p := by
  let S := sixGateIntegralRing p
  unfold lowerHarmonic
  apply S.sum_mem
  intro j hj
  rw [one_div, ← inv_pow]
  exact S.pow_mem (inv_nat_mem_of_lt p j (mem_Icc.mp hj).1
    ((mem_Icc.mp hj).2.trans_lt h)) _

private theorem ratValAtLeast_zero_of_mem {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hq : q ∈ sixGateIntegralRing p) : RatValAtLeast p 0 q := by
  change 0 ≤ padicValRat p q at hq
  exact Or.inr (by exact_mod_cast hq)

theorem fourEntry_gauss_of_large_prime (n p : ℕ) [Fact p.Prime]
    (hp : 54*n < p)
    (f g : ℚ[X]) (hf : PolyInSubring (sixGateIntegralRing p) f)
    (hg : PolyInSubring (sixGateIntegralRing p) g) :
    GaussAtLeast p 0 (fourEntry n f g) := by
  let S := sixGateIntegralRing p
  unfold fourEntry
  apply gaussAtLeast_sum
  intro k hk
  rw [← kernelPoleSet_eq_poleList] at hk
  have hk' := kernel_pole_address_bounds n k hk
  apply gaussAtLeast_sum
  intro ℓ _
  have hprincipal : RatValAtLeast p 0 ((ℓ+3).choose 4 * localPrincipal n k ℓ f g) :=
    ratValAtLeast_zero_of_mem
      (S.mul_mem (natCast_mem S _) (principal_mem_of_large_prime n p k ℓ hp hk f g hf hg))
  have hh : lowerHarmonic (ℓ+4) (k-10*n-1) ∈ S :=
    lowerHarmonic_mem_of_lt p _ _ (by omega)
  have hz : GaussAtLeast p 0
      (zetaSymbol ℓ - MvPolynomial.C (lowerHarmonic (ℓ+4) (k-10*n-1))) := by
    unfold zetaSymbol
    rw [sub_eq_add_neg, add_comm, ← map_neg]
    have h := gaussAtLeast_affine (p := p) (a := 0) (σ := Fin 4)
      (fun i => if ℓ = 3+2*i.val then 1 else 0)
      (ratValAtLeast_zero_of_mem (S.neg_mem hh))
      (fun i => by split_ifs <;> exact ratValAtLeast_zero_of_mem (by first | exact S.one_mem | exact S.zero_mem))
    simpa only [apply_ite, map_one, map_zero, ite_mul, one_mul, zero_mul] using h
  simpa only [add_zero] using gaussAtLeast_mul (gaussAtLeast_C hprincipal) hz

theorem Hpow_gauss_of_large_prime (n p : ℕ) [Fact p.Prime] (hp : 54*n < p) :
    GaussAtLeast p 0 (Hpow n).det := by
  have h := gaussAtLeast_det_separable (Hpow n) (fun _ => 0) (fun _ => 0) (fun i j => by
    simpa only [zero_add, Hpow] using fourEntry_gauss_of_large_prime n p hp _ _
      (polyInSubring_pow (polyInSubring_X (S := sixGateIntegralRing p)) (2*i.val))
      (polyInSubring_pow (polyInSubring_X (S := sixGateIntegralRing p)) (2*j.val)))
  simpa using h

private theorem basisFactor_mem_large (n p : ℕ) [Fact p.Prime] (hp : 140*n < p) :
    basisFactor n ∈ sixGateIntegralRing p := by
  let S := sixGateIntegralRing p
  unfold basisFactor
  apply S.pow_mem _ 2
  apply S.prod_mem
  intro i _
  have hi := i.isLt
  unfold fourRank at hi
  unfold B40a.squareScaling
  split_ifs
  · exact S.one_mem
  · rw [div_eq_mul_inv]
    exact S.mul_mem (natCast_mem S 2) (inv_factorial_mem_of_lt p (2*i.val) (by omega))

theorem content_integral_of_large_prime (n p : ℕ) [Fact p.Prime] (hp : 140*n < p) :
    0 ≤ padicValRat p (content n) := by
  apply content_padicValRat_ge_of_coeff n p 0 le_rfl
  rw [Hpoly_det_eq_basisFactor_mul]
  intro m
  have h := gaussAtLeast_mul (gaussAtLeast_C (ratValAtLeast_zero_of_mem
    (basisFactor_mem_large n p hp))) (Hpow_gauss_of_large_prime n p (by omega)) m
  apply (ratValAtLeast_intCast_iff (a := 0)).mp
  simpa using h

theorem content_den_prime_le (n p : ℕ) (hp : p ∈ (content n).den.primeFactors) :
    p ≤ 140 * n := by
  by_contra! h
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hval := content_integral_of_large_prime n p h
  have hden := sixGateIntegralRing_den_not_dvd p (content n) hval
  exact hden (Nat.dvd_of_mem_primeFactors hp)

end OddZetaFour.G46.Arithmetic

