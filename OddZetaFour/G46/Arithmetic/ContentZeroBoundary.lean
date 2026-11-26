import OddZetaFour.G46.Arithmetic.TotalRate

/-! Totalized inverse: the logarithmic argument is conditional on a
nonzero rational, while the zero case is immediate. -/

noncomputable section

open Finset

namespace OddZetaFour.G46.Arithmetic

theorem inv_content_le_exp_of_signedPrimeBound (n : ℕ) (B : ℝ)
    (h : (∑ p ∈ scaledPrimes n 0 140, signedPrimeExponent n p * Real.log (p : ℝ)) ≤ B) :
    |(content n : ℝ)|⁻¹ ≤ Real.exp B := by
  by_cases hz : content n = 0
  · rw [hz, Rat.cast_zero, abs_zero, inv_zero]
    exact (Real.exp_pos B).le
  · let S := scaledPrimes n 0 140
    have hp (p : ℕ) (hp : p ∈ S) : p.Prime := by
      change p ∈ scaledPrimes n 0 140 at hp
      rw [scaledPrimes_zero_140] at hp
      exact (Nat.mem_primesLE.mp hp).2
    have hcover : (content n).den.primeFactors ⊆ S := by
      intro p hp
      change p ∈ scaledPrimes n 0 140
      rw [scaledPrimes_zero_140]
      exact Nat.mem_primesLE.mpr ⟨content_den_prime_le n p hp, Nat.prime_of_mem_primeFactors hp⟩
    have hlog := neg_log_abs_le_signed_prime_cover _ hz S hp hcover
    have hpos : 0 < |(content n : ℝ)| := abs_pos.mpr (by exact_mod_cast hz)
    rw [← Real.exp_log (inv_pos.mpr hpos), Real.log_inv]
    exact Real.exp_le_exp.mpr (hlog.trans h)

end OddZetaFour.G46.Arithmetic

