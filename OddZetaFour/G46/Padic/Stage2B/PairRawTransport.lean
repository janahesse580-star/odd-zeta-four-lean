import OddZetaFour.G46.Padic.Stage2B.PairHarmonic
import OddZetaFour.G46.Padic.Stage2B.PairTransfer

/-! Align the endpoint, harmonic and polynomial residues in a single raw quotient. -/

noncomputable section
open Polynomial

namespace OddZetaFour.G46.Padic

theorem localQuotient_raise_index (A D : ℚ[X]) (s j : ℕ) (hD : D.coeff 0 ≠ 0) :
    localQuotient (X^s*A) D (j+s) = localQuotient A D j := by
  rw [localQuotient_X_pow_mul _ _ _ _ hD,ite_eq_left (by omega),Nat.add_sub_cancel]

private theorem near_pow_nonzero (p : ℚ) (m : ℕ) (hp : p ≠ 0) :
    ((X-C p)^m).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero,eval_pow,eval_sub,eval_X,eval_C,zero_sub]
  exact pow_ne_zero _ (neg_ne_zero.mpr hp)

private theorem near_den_nonzero (D : ℚ[X]) (p : ℚ) (m : ℕ)
    (hD : D.coeff 0 ≠ 0) (hp : p ≠ 0) : (D*(X-C p)^m).coeff 0 ≠ 0 := by
  rw [mul_coeff_zero]
  exact mul_ne_zero hD (near_pow_nonzero p m hp)

/-- Endpoint at the Taylor root. The pole order already includes the
singular fifth inverse power, so only the other factor is cleared. -/
theorem collision_endpoint_left_common (A D : ℚ[X]) (p : ℚ) (m j : ℕ)
    (hD : D.coeff 0 ≠ 0) (hp : p ≠ 0) :
    localQuotient A (D*(X-C p)^m) (j+5) =
      localQuotient (A*(X-C p)^5) (D*(X-C p)^(m+5)) (j+5) := by
  rw [pow_add,← mul_assoc,localQuotient_cancel_common _ _ _
    (near_den_nonzero D p m hD hp) (near_pow_nonzero p 5 hp)]

/-- Endpoint at the other root. Its fifth inverse power is already in the
common denominator, and the numerator needs five zero Taylor terms. -/
theorem collision_endpoint_right_common (A D : ℚ[X]) (p : ℚ) (m j : ℕ)
    (hD : D.coeff 0 ≠ 0) (hp : p ≠ 0) :
    localQuotient A (D*(X-C p)^(m+5)) j =
      localQuotient (X^5*A) (D*(X-C p)^(m+5)) (j+5) :=
  (localQuotient_raise_index _ _ _ _ (near_den_nonzero D p (m+5) hD hp)).symm

/-- Polynomial multipliers and the unmatched harmonic Taylor polynomial
enter with both the extra denominator factor and five zero coefficients. -/
theorem collision_ordinary_common (A D : ℚ[X]) (p : ℚ) (m j : ℕ)
    (hD : D.coeff 0 ≠ 0) (hp : p ≠ 0) :
    localQuotient A (D*(X-C p)^m) j =
      localQuotient (X^5*(A*(X-C p)^5)) (D*(X-C p)^(m+5)) (j+5) := by
  rw [localQuotient_raise_index _ _ _ _ (near_den_nonzero D p (m+5) hD hp),
    pow_add,← mul_assoc,localQuotient_cancel_common _ _ _
      (near_den_nonzero D p m hD hp) (near_pow_nonzero p 5 hp)]

end OddZetaFour.G46.Padic
