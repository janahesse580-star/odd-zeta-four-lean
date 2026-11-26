import OddZetaFour.G46.Arithmetic.Content

/-! Signed prime summation preserves positive valuations of the content inside
the cutoff. The only omitted contributions are from numerator primes. -/

noncomputable section

open Finset

namespace OddZetaFour.G46.Arithmetic

def signedPrimeExponent (n p : ℕ) : ℝ :=
  -(padicValRat p (content n) : ℝ)

theorem signedPrimeExponent_le_primeExponent (n p : ℕ) :
    signedPrimeExponent n p ≤ primeExponent n p := by
  unfold signedPrimeExponent primeExponent
  rw [← Int.cast_neg]
  exact_mod_cast le_max_right (0 : ℤ) (-padicValRat p (content n))

private theorem padicValNat_eq_zero_of_not_mem (a p : ℕ) (ha : a ≠ 0) (hp : p.Prime)
    (h : p ∉ a.primeFactors) : padicValNat p a = 0 :=
  padicValNat.eq_zero_of_not_dvd (fun hd => h (Nat.mem_primeFactors.mpr ⟨hp, hd, ha⟩))

private theorem sum_prime_valuations_le_log_nat (a : ℕ) (ha : a ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    (∑ p ∈ S, (padicValNat p a : ℝ) * Real.log (p : ℝ)) ≤ Real.log (a : ℝ) := by
  rw [log_nat_eq_prime_cost a ha]
  let T := S ∩ a.primeFactors
  have hsub : T ⊆ S := fun p hp => (mem_inter.mp hp).1
  have hz : ∀ p ∈ S, p ∉ T → (padicValNat p a : ℝ) * Real.log (p : ℝ) = 0 := by
    intro p hp hnot
    have hpa : p ∉ a.primeFactors := fun hpa => hnot (mem_inter.mpr ⟨hp, hpa⟩)
    simp [padicValNat_eq_zero_of_not_mem a p ha (hS p hp) hpa]
  rw [← sum_subset hsub hz]
  apply sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_inter.mp hp).2)
  intro p hp _
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))

private theorem sum_prime_valuations_eq_log_nat (a : ℕ) (ha : a ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hcover : a.primeFactors ⊆ S) :
    (∑ p ∈ S, (padicValNat p a : ℝ) * Real.log (p : ℝ)) = Real.log (a : ℝ) := by
  rw [log_nat_eq_prime_cost a ha]
  symm
  apply sum_subset hcover
  intro p hp hnot
  simp [padicValNat_eq_zero_of_not_mem a p ha (hS p hp) hnot]

/-- Denominator support suffices for a signed upper bound on the true logarithm. -/
theorem neg_log_abs_le_signed_prime_cover (q : ℚ) (hq : q ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hcover : q.den.primeFactors ⊆ S) :
    -Real.log |(q : ℝ)| ≤ ∑ p ∈ S, -(padicValRat p q : ℝ) * Real.log (p : ℝ) := by
  have hn : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hden : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hnpos : (0 : ℝ) < (q.num.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hqR : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den q).symm
  have habs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [hqR, abs_div, abs_of_pos hden]
    congr 1
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have heq : (∑ p ∈ S, -(padicValRat p q : ℝ) * Real.log (p : ℝ)) =
      (∑ p ∈ S, (padicValNat p q.den : ℝ) * Real.log (p : ℝ)) -
      (∑ p ∈ S, (padicValNat p q.num.natAbs : ℝ) * Real.log (p : ℝ)) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    rw [padicValRat_def, padicValInt]
    push_cast
    simp only [← padicValRat_of_nat, Int.cast_natCast]
    ring
  rw [habs, Real.log_div hnpos.ne' hden.ne', heq,
    sum_prime_valuations_eq_log_nat q.den q.den_nz S hS hcover]
  linarith only [sum_prime_valuations_le_log_nat q.num.natAbs hn S hS]

theorem inv_content_le_exp_signed_prime_cover (n : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hcover : (content n).den.primeFactors ⊆ S) :
    |(content n : ℝ)|⁻¹ ≤ Real.exp (∑ p ∈ S, signedPrimeExponent n p * Real.log (p : ℝ)) := by
  have hpos : 0 < |(content n : ℝ)| := abs_pos.mpr (by exact_mod_cast content_ne_zero n)
  rw [← Real.exp_log (inv_pos.mpr hpos), Real.log_inv]
  exact Real.exp_le_exp.mpr (neg_log_abs_le_signed_prime_cover _ (content_ne_zero n) S hS hcover)

end OddZetaFour.G46.Arithmetic

