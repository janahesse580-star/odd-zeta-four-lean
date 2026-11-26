import OddZetaFour.G46.Padic.Stage2B.PairEndpoints

/-! Finite common-denominator identities for the collision residue. -/

noncomputable section
open Polynomial Finset

namespace OddZetaFour.G46.Padic

theorem localQuotient_mul_reciprocal_trunc (A D U : ℚ[X]) (j : ℕ)
    (hD : D.coeff 0 ≠ 0) (hU : U.coeff 0 ≠ 0) :
    localQuotient A (D*U) j =
      localQuotient (A*truncSeries (j+1) (localQuotient 1 U)) D j := by
  let Q := truncSeries (j+1) (localQuotient 1 U)
  let T := truncSeries (j+1) (localQuotient (A*Q) D)
  have hQ : X^(j+1) ∣ 1-U*Q := truncSeries_localQuotient_congruence 1 U hU _
  have hT : X^(j+1) ∣ A*Q-D*T := truncSeries_localQuotient_congruence _ D hD _
  have he : A-(D*U)*T = A*(1-U*Q) + U*(A*Q-D*T) := by ring
  have hmod : X^(j+1) ∣ A-(D*U)*T := by
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hQ _) (dvd_mul_of_dvd_right hT _)
  have hDU : (D*U).coeff 0 ≠ 0 := by rw [mul_coeff_zero]; exact mul_ne_zero hD hU
  rw [localQuotient_eq_coeff_of_congruence _ _ _ hDU _ hmod _ (Nat.lt_succ_self _)]
  simp [Q,T,truncSeries_coeff,Nat.lt_succ_self]

/-- The two resonant terms and the ordinary multiplier terms fit a single
Laurent coefficient. This identity accounts for both copies of order five. -/
theorem collision_localQuotient_combine (A D Q T : ℚ[X]) (ra : ℕ)
    (hra : 0 < ra) (hD : D.coeff 0 ≠ 0) (hQ : Q.coeff 0 ≠ 0) :
    localQuotient A D (ra+4) + localQuotient A (D*Q) (ra-1) +
      localQuotient (A*T) D (ra-1) =
      localQuotient (A*(Q+X^5+Q*X^5*T)) (D*Q) (ra+4) := by
  have hDQ : (D*Q).coeff 0 ≠ 0 := by rw [mul_coeff_zero]; exact mul_ne_zero hD hQ
  have hmove : A*(Q+X^5+Q*X^5*T) = A*Q + X^5*A + X^5*((A*T)*Q) := by ring
  rw [hmove,localQuotient_add,localQuotient_add,
    localQuotient_X_pow_mul A _ _ _ hDQ,localQuotient_X_pow_mul ((A*T)*Q) _ _ _ hDQ,
    ite_eq_left (by omega : 5 ≤ ra+4),show ra+4-5 = ra-1 by omega,
    localQuotient_cancel_common A D Q hD hQ,
    localQuotient_cancel_common (A*T) D Q hD hQ,
    ite_eq_left (by omega : 5 ≤ ra+4)]

end OddZetaFour.G46.Padic
