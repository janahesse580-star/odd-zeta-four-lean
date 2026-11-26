import OddZetaFour.G46.Padic.Stage2B.IsolatedJets

/-! The isolated head is the finite Hasse form of the full evaluation. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

theorem localQuotient_common_scalar (A D : ℚ[X]) (c : ℚ) (hc : c ≠ 0) (j : ℕ) :
    localQuotient (C c*A) (C c*D) j = localQuotient A D j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [localQuotient.eq_def (C c*A),localQuotient.eq_def A]
    simp_rw [coeff_C_mul, show ∀ i : Fin j, localQuotient (C c*A) (C c*D) i.val =
      localQuotient A D i.val from fun i => ih i.val i.isLt, mul_assoc]
    rw [← Finset.mul_sum, ← mul_sub, mul_div_mul_left _ _ hc]

theorem localQuotient_scalar_den (A D : ℚ[X]) (c : ℚ) (hc : c ≠ 0) (j : ℕ) :
    localQuotient A (C c*D) j = c⁻¹ * localQuotient A D j := by
  have h := localQuotient_common_scalar A D c hc j
  rw [localQuotient_C_mul] at h
  rw [← h,← mul_assoc,inv_mul_cancel₀ hc,one_mul]

theorem localQuotient_X_pow (A D : ℚ[X]) (hD : D.coeff 0 ≠ 0) (i j : ℕ) :
    localQuotient (X^i*A) D j =
      if i ≤ j then localQuotient A D (j-i) else 0 := by
  let U := truncatedQuotient A D (j+1)
  have hU : X^(j+1) ∣ A-D*U := truncatedQuotient_dvd A D hD (j+1)
  have hmod : X^(j+1) ∣ X^i*A-D*(X^i*U) := by
    rw [show X^i*A-D*(X^i*U)=X^i*(A-D*U) by ring]
    exact dvd_mul_of_dvd_right hU _
  rw [localQuotient_eq_coeff_of_congruence _ _ _ hD _ hmod _ (Nat.lt_succ_self _),
    coeff_X_pow_mul']
  split_ifs
  · rw [localQuotient_eq_coeff_of_congruence _ _ _ hD _ hU _ (by omega)]
  · rfl

/-- The finite quotient supplying the isolated block. Both its constant
coefficient and the inverse required by the isolated block are local units. -/
theorem isolated_Hasse_head (p d : ℕ) [hp : Fact p.Prime] (hd₀ : 3 ≤ d) (hd₁ : d ≤ 5)
    (A D : ℚ[X]) (hA : PolyInSubring (sixGateIntegralRing p) A)
    (hD : PolyInSubring (sixGateIntegralRing p) D)
    (ha : A.coeff 0 ≠ 0) (hav : padicValRat p (A.coeff 0) = 0)
    (hb : D.coeff 0 ≠ 0) (hbv : padicValRat p (D.coeff 0) = 0) :
    ∃ U : ℚ[X], PolyInSubring (sixGateIntegralRing p) U ∧
      U.coeff 0 ≠ 0 ∧ padicValRat p (U.coeff 0) = 0 ∧ ∀ F G : ℚ[X],
        (p : ℚ)^6 * localQuotient (X^(5-d)*(A*(F*G))) (((X-C (p : ℚ))^10)*D) 4 =
          ∑ i : Fin d, ∑ j : Fin d, F.coeff i.val * isolatedHead p d U.coeff i j * G.coeff j.val := by
  let S := sixGateIntegralRing p
  let V : ℚ[X] := C (p : ℚ)*X
  let A' := A.comp V
  let D' := (X-1)^10 * D.comp V
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hV : PolyInSubring S V :=
    polyInSubring_mul (polyInSubring_C (natCast_mem _ _)) polyInSubring_X
  have hDm : PolyInSubring S D' := polyInSubring_mul
    (polyInSubring_pow (polyInSubring_sub polyInSubring_X (by simpa using
      (polyInSubring_C (S.one_mem)))) _) (polyInSubring_comp hD hV)
  have hAval : A'.coeff 0 = A.coeff 0 := by
    change (A.comp (C (p : ℚ)*X)).coeff 0 = _
    rw [comp_C_mul_X_coeff,pow_zero,mul_one]
  have hDval : D'.coeff 0 = D.coeff 0 := by
    norm_num [D', coeff_zero_eq_eval_zero, eval_comp, V]
  have hD₀ : D'.coeff 0 ≠ 0 := by rw [hDval]; exact hb
  have hDi : (D'.coeff 0)⁻¹ ∈ S := by
    rw [hDval]; exact sixGateIntegralRing_inv_of_unit p _ hb hbv
  let U := truncatedQuotient A' D' d
  have hU : PolyInSubring S U := truncatedQuotient_in_subring (polyInSubring_comp hA hV) hDm hDi d
  have huv := truncatedQuotient_coeff_zero A' D' (show 1 ≤ d by omega)
  change U.coeff 0 = A'.coeff 0/D'.coeff 0 at huv
  rw [hAval,hDval] at huv
  refine ⟨U,hU,by rw [huv]; exact div_ne_zero ha hb, by rw [huv,padicValRat.div ha hb,hav,hbv,sub_zero], ?_⟩
  intro F G
  let B := (X-C (p : ℚ))^10 * D
  let J := F.comp V * G.comp V
  have hB₀ : B.coeff 0 ≠ 0 := by
    have hBcoeff : B.coeff 0 = (-(p : ℚ))^10 * D.coeff 0 := by
      simp [B,coeff_zero_eq_eval_zero]
    rw [hBcoeff]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hp0)) hb
  have hB : B.comp V = C ((p : ℚ)^10)*D' := by
    have hL : (X-C (p : ℚ)).comp V = C (p : ℚ)*(X-1) := by
      simp only [sub_comp,X_comp,C_comp,V]; ring
    dsimp only [B]
    rw [mul_comp,pow_comp,hL,mul_pow,← C_pow]
    simp only [D',mul_assoc]
  have hφ : (A*(F*G)).comp V = A'*J := by simp [A',J,mul_comp]
  have hJ : localQuotient (A'*J) D' (d-1) = (U*J).coeff (d-1) := by
    have hdiv : X^d ∣ A' - D'*U := truncatedQuotient_dvd A' D' hD₀ d
    apply localQuotient_eq_coeff_of_congruence _ _ _ hD₀ d _ _ (by omega)
    rw [show A'*J-D'*(U*J)=(A'-D'*U)*J by ring]
    exact dvd_mul_of_dvd_left hdiv _
  rw [localQuotient_X_pow _ _ hB₀, ite_eq_left (by omega),show 4-(5-d) = d-1 by omega,
    isolatedHead_jet_coefficient p d U F G hp0 (by omega)]
  have hs := localQuotient_scale (A*(F*G)) B (p : ℚ) (d-1)
  rw [show C (p : ℚ)*X = V by rfl,hφ,hB,localQuotient_scalar_den _ _ _
    (pow_ne_zero _ hp0),hJ] at hs
  have hco :
      (U*J).coeff (d-1) = (F.comp V * (G.comp V * U)).coeff (d-1) := by
    congr 1
    simp [J,mul_assoc,mul_comm,mul_left_comm]
  rw [hco] at hs
  change (p : ℚ)^6*localQuotient (A*(F*G)) B (d-1) =
    (p : ℚ)^(-3-(d : ℤ))*(F.comp V * (G.comp V*U)).coeff (d-1)
  interval_cases d <;> norm_num [zpow_neg] at hs ⊢ <;>
    field_simp [hp0] at hs ⊢ <;> linear_combination -hs

end OddZetaFour.G46.Padic
