import OddZetaFour.G46.Arithmetic.LargePrimeSupport
import OddZetaFour.G46.Arithmetic.WeightedPNT
import OddZetaFour.G46.Certificate.Generated.ArithmeticTotal

/-! Exact signed-prime partition and the final rounding step for G46. -/

noncomputable section

open Filter Finset

namespace OddZetaFour.G46.Arithmetic

theorem scaledPrimes_zero_140 (n : ℕ) : scaledPrimes n 0 140 = Nat.primesLE (140*n) := by
  ext p
  rw [mem_scaledPrimes (by norm_num : (0 : ℝ) ≤ 140), Nat.mem_primesLE]
  constructor
  · rintro ⟨hp, hp₀, hb⟩
    exact ⟨by exact_mod_cast hb, hp⟩
  · rintro ⟨hle, hp⟩
    refine ⟨hp, ?_, by exact_mod_cast hle⟩
    simpa using (show (0 : ℝ) < p by exact_mod_cast hp.pos)

theorem inv_content_le_exp_signedCost (n : ℕ) :
    |(content n : ℝ)|⁻¹ ≤ Real.exp
      (∑ p ∈ scaledPrimes n 0 140, signedPrimeExponent n p * Real.log (p : ℝ)) := by
  rw [scaledPrimes_zero_140]
  apply inv_content_le_exp_signed_prime_cover
  · intro p hp
    exact (Nat.mem_primesLE.mp hp).2
  · intro p hp
    exact Nat.mem_primesLE.mpr ⟨content_den_prime_le n p hp, Nat.prime_of_mem_primeFactors hp⟩

theorem signedCost_split_five (n : ℕ) :
    scaledCost n 0 140 = scaledCost n 0 (11/20) + scaledCost n (11/20) 25 +
      scaledCost n 25 31 + scaledCost n 31 46 + scaledCost n 46 140 := by
  rw [scaledCost_split n 0 46 140 (by norm_num) (by norm_num) (by norm_num),
    scaledCost_split n 0 31 46 (by norm_num) (by norm_num) (by norm_num),
    scaledCost_split n 0 25 31 (by norm_num) (by norm_num) (by norm_num),
    scaledCost_split n 0 (11/20) 25 (by norm_num) (by norm_num) (by norm_num)]

theorem arithmeticBudget_add_slack_le :
    Certificate.arithmeticBudget + (1/1000 : ℚ) ≤ (6050/1000 : ℚ) := by
  rw [Certificate.arithmeticBudget_exact]
  decide +kernel

/-- Apply the strict certified margin to rates on the five actual signed sums. -/
theorem eventually_inv_content_le_of_band_rates (small middle shortLow shortHigh high : ℝ)
    (hbudget : small + middle + shortLow + shortHigh + high ≤ (Certificate.arithmeticBudget : ℝ))
    (hs : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, scaledCost n 0 (11/20) ≤ small + δ)
    (hm : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, scaledCost n (11/20) 25 ≤ middle + δ)
    (hl : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, scaledCost n 25 31 ≤ shortLow + δ)
    (hh : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, scaledCost n 31 46 ≤ shortHigh + δ)
    (ht : ∀ δ > 0, ∀ᶠ n : ℕ in atTop, scaledCost n 46 140 ≤ high + δ) :
    ∀ᶠ n : ℕ in atTop, |(content n : ℝ)|⁻¹ ≤
      Real.exp ((6050/1000 : ℝ) * normalizer n) := by
  have hslack : (Certificate.arithmeticBudget : ℝ) + 1/1000 ≤ (6050/1000 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr arithmeticBudget_add_slack_le
    norm_num at h ⊢
    exact h
  filter_upwards [eventually_gt_atTop (0 : ℕ), hs (1/5000) (by norm_num),
    hm (1/5000) (by norm_num), hl (1/5000) (by norm_num),
    hh (1/5000) (by norm_num), ht (1/5000) (by norm_num)] with n hn h₁ h₂ h₃ h₄ h₅
  have hrate : scaledCost n 0 140 ≤ (6050/1000 : ℝ) := by
    rw [signedCost_split_five]
    linarith only [h₁, h₂, h₃, h₄, h₅, hbudget, hslack]
  refine (inv_content_le_exp_signedCost n).trans (Real.exp_le_exp.mpr ?_)
  unfold scaledCost at hrate
  exact (div_le_iff₀ (normalizer_pos n hn)).mp hrate

end OddZetaFour.G46.Arithmetic

