import OddZetaFour.G46.Padic.Stage2B.PairHarmonic
import OddZetaFour.G46.Padic.Stage2B.PairTransfer

/-! Transfer of harmonic endpoint residues between the two colliding poles. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

theorem localQuotient_trunc_with_extra (A D B Q : ℚ[X]) (j : ℕ)
    (hD : D.coeff 0 ≠ 0) (hB : B.coeff 0 ≠ 0) (hQ : X^(j+1) ∣ A-D*Q) :
    localQuotient A (D*B) j = localQuotient Q B j := by
  let T := truncSeries (j+1) (localQuotient Q B)
  have ht : X^(j+1) ∣ A-(D*B)*T := by
    have h : A-(D*B)*T = (A-D*Q)+D*(Q-B*T) := by ring
    rw [h]
    exact dvd_add hQ (dvd_mul_of_dvd_right (truncSeries_localQuotient_congruence Q B hB (j+1)) _)
  have hn : (D*B).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero]
    exact mul_ne_zero hD hB
  rw [localQuotient_eq_coeff_of_congruence _ _ _ hn (j+1) ht j (by omega)]
  exact (truncSeries_coeff _ _ _).trans (ite_eq_left (by omega))

private theorem two_pole_monic_degree (a b : ℚ) (ra rb : ℕ) :
    (((X-C a)^ra*(X-C b)^rb).degree : WithBot ℕ) = ((ra+rb : ℕ) : WithBot ℕ) := by
  have ha := (monic_X_sub_C a).pow ra
  have hb := (monic_X_sub_C b).pow rb
  rw [degree_eq_natDegree (ha.mul hb).ne_zero,natDegree_mul ha.ne_zero hb.ne_zero]
  simp

theorem finite_inverse_five_transfer (a b : ℚ) (ell : ℕ) (hab : a ≠ b)
    (he0 : 0 < ell) (he1 : ell ≤ 10) :
    localQuotient 1 ((X+C (b-a))^5) (ell-1) = -(((ell+3).choose 4 : ℚ)/(a-b)^(ell+4)) := by
  let D : ℚ[X] := (X-C a)^5 * (X-C b)^ell
  let u := pairLaurentCoeff 1 1 a b 5 ell
  let v := pairLaurentCoeff 1 1 b a ell 5
  let V := clearedPrincipalSide a b 5 ell u + clearedPrincipalSide b a ell 5 v
  obtain ⟨W,hW⟩ := exists_paired_laurent_clearing (1 : ℚ[X]) 1 a b 5 ell hab (by simp) (by simp)
  change (1 : ℚ[X]) = 1*V + D*W at hW
  have hm : D.Monic := ((monic_X_sub_C a).pow 5).mul ((monic_X_sub_C b).pow ell)
  have hV : V.degree < D.degree := by
    have hU := clearedPrincipalSide_degree_lt a b 5 ell u
    have hW := clearedPrincipalSide_degree_lt b a ell 5 v
    rw [Nat.add_comm ell 5] at hW
    rw [show D.degree = ((5+ell : ℕ) : WithBot ℕ) from two_pole_monic_degree a b 5 ell]
    exact (degree_add_le _ _).trans_lt (max_lt hU hW)
  have h1 : (1 : ℚ[X]).degree < D.degree := by
    rw [degree_one,show D.degree = ((5+ell : ℕ) : WithBot ℕ) from two_pole_monic_degree a b 5 ell]
    exact_mod_cast (show 0 < 5+ell by omega)
  have he : V = 1 := proper_remainder_unique hm (isCoprime_one_right) hV h1 hW
    (show (1 : ℚ[X]) = 1*1+D*0 by simp)
  have hce := congrArg (fun P : ℚ[X] => P.coeff (5+ell-1)) he
  change (clearedPrincipalSide a b 5 ell u + clearedPrincipalSide b a ell 5 v).coeff (5+ell-1) =
    (1 : ℚ[X]).coeff (5+ell-1) at hce
  rw [coeff_add,clearedPrincipalSide_top a b 5 ell (by decide) u,
    show 5+ell-1=ell+5-1 by omega,clearedPrincipalSide_top b a ell 5 he0 v] at hce
  rw [coeff_one,ite_eq_right (by omega)] at hce
  simp only [u,v,pairLaurentCoeff,taylor_one,C_1,one_mul,taylor_pow,taylor_sub_at,Nat.sub_zero] at hce
  rw [localQuotient_inverse_power_four (a-b) ell (sub_ne_zero.mpr hab) he1] at hce
  linarith only [hce]

theorem pair_residue_extended_eq_neg_Hasse (A D : ℚ[X]) (a b : ℚ) (ra rb : ℕ)
    (hr : 0 < ra) (hrmax : ra ≤ 10) (hab : a ≠ b)
    (hD : (taylor a (D*(X-C b)^rb)).coeff 0 ≠ 0) :
    pairResidueAt A D a b ra (rb+5) =
      -principalHasseFour b a ra (pairLaurentCoeff A D a b ra rb) := by
  let S := taylor a (D*(X-C b)^rb)
  let U := taylor a ((X-C b)^5)
  let Q := truncSeries ra (localQuotient (taylor a A) S)
  have hU : U.coeff 0 ≠ 0 := by
    simp only [U,taylor_coeff_zero,eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr hab)
  have hQU : X^(ra-1+1) ∣ taylor a A-S*Q := by
    rw [show ra-1+1=ra by omega]
    exact truncSeries_localQuotient_congruence _ _ hD ra
  have hden : taylor a (D*(X-C b)^(rb+5)) = S*U := by
    simp only [S,U,pow_add,taylor_mul,mul_assoc]
  rw [pairResidueAt,hden,localQuotient_trunc_with_extra _ _ _ _ _ hD hU hQU]
  dsimp only [Q]
  rw [truncSeries,localQuotient_sum,principalHasseFour,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hi := i.isLt
  have hdiff : ra-1-(ra-1-i.val)=i.val := by omega
  rw [← C_mul_X_pow_eq_monomial,localQuotient_C_mul,← mul_one (X^(ra-1-i.val)),
    localQuotient_X_pow_mul 1 U _ _ hU,ite_eq_left (by omega),hdiff]
  have he := finite_inverse_five_transfer b a (i.val+1) hab.symm (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at he
  change localQuotient _ _ _ * localQuotient 1 U i.val = _
  simp only [U,taylor_pow,taylor_sub_at,pairLaurentCoeff,← mul_neg,he,S]

/-- An unmatched sample point can use the same order-five multiplier even
when it is not a pole of the original kernel. -/
theorem ordinary_sample_residue_transfer (A D : ℚ[X]) (a u : ℚ) (ra : ℕ)
    (hra : 0 < ra) (hrmax : ra ≤ 10) (hu : a ≠ u)
    (hD : (taylor a D).coeff 0 ≠ 0) :
    localQuotient (taylor a A) (taylor a (D*(X-C u)^5)) (ra-1) =
      -principalHasseFour u a ra (fun i => localQuotient (taylor a A) (taylor a D) (ra-1-i.val)) := by
  have hD' : (taylor a (D*(X-C u)^0)).coeff 0 ≠ 0 := by simpa using hD
  have hv : pairLaurentCoeff A D a u ra 0 =
      (fun i => localQuotient (taylor a A) (taylor a D) (ra-1-i.val)) := by
    funext i
    unfold pairLaurentCoeff
    rw [pow_zero,mul_one]
  simpa only [pairResidueAt, hv, zero_add] using
    pair_residue_extended_eq_neg_Hasse A D a u ra 0 hra hrmax hu hD'

/-- The resonant endpoints transfer to the first pole after normalization.
The second-pole term is accounted for by the extended monic denominator. -/
theorem collision_endpoint_transfer (n k l : ℕ) [Fact (windowPrime n).Prime]
    (hk : k ∈ kernelPoleSet n) (hl : l ∈ kernelPoleSet n) (hne : k ≠ l)
    (hsepa : ∀ t ∈ ((kernelPoleSet n).erase k).erase l, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-k)
    (hsepb : ∀ t ∈ ((kernelPoleSet n).erase l).erase k, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-l)
    (A : ℚ[X]) (hA : PolyInSubring (sixGateIntegralRing (windowPrime n)) A) :
    let a := -(k : ℚ)
    let b := -(l : ℚ)
    let ra := poleOrder n k
    let rb := poleOrder n l
    let D := pairFarFactor n k l
    ∃ z : ℚ, z ∈ sixGateIntegralRing (windowPrime n) ∧
      principalHasseFour a b rb (pairLaurentCoeff A D b a rb ra) -
        principalHasseFour b a ra (pairLaurentCoeff A D a b ra rb) =
          pairResidueAt A D a b (ra+5) rb + pairResidueAt A D a b ra (rb+5) - z := by
  let a := -(k : ℚ)
  let b := -(l : ℚ)
  let ra := poleOrder n k
  let rb := poleOrder n l
  let D := pairFarFactor n k l
  have hka : 0 < ra := by
    change 0 < poleOrder n k
    rw [← kernelPoleOrder_eq_poleOrder]
    exact kernel_pole_order_positive n k hk
  have hkb : 0 < rb := by
    change 0 < poleOrder n l
    rw [← kernelPoleOrder_eq_poleOrder]
    exact kernel_pole_order_positive n l hl
  have hma : ra ≤ 10 := by
    change poleOrder n k ≤ 10
    rw [← kernelPoleOrder_eq_poleOrder]
    exact kernel_pole_order_le n k
  have hmb : rb ≤ 10 := by
    change poleOrder n l ≤ 10
    rw [← kernelPoleOrder_eq_poleOrder]
    exact kernel_pole_order_le n l
  have hab : a ≠ b := fun h => hne (by exact_mod_cast (neg_injective h))
  have hDa : (taylor a (D*(X-C b)^rb)).coeff 0 ≠ 0 := by
    rw [taylor_coeff_zero,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    exact mul_ne_zero (pair_far_eval_ne_zero n k l) (pow_ne_zero _ (sub_ne_zero.mpr hab))
  have hDb : (taylor b (D*(X-C a)^ra)).coeff 0 ≠ 0 := by
    have hf := pair_far_eval_ne_zero n l k
    rw [pairFarFactor_comm n l k] at hf
    rw [taylor_coeff_zero,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    exact mul_ne_zero hf (pow_ne_zero _ (sub_ne_zero.mpr hab.symm))
  have ha := pair_residue_extended_eq_neg_Hasse A D a b ra rb hka hma hab hDa
  have hb := pair_residue_extended_eq_neg_Hasse A D b a rb ra hkb hmb hab.symm hDb
  let z := pairResidueAt A D a b (ra+5) rb + pairResidueAt A D b a rb (ra+5)
  have hz : z ∈ sixGateIntegralRing (windowPrime n) := by
    have h := collision_proper_pair_numerator_integral_orders n k l (ra+5) rb hne hsepa hsepb A hA
      (ra+5+rb-1)
    change (pairLaurentNumerator A D a b (ra+5) rb).coeff (ra+5+rb-1) ∈ _ at h
    rw [pairLaurentNumerator,coeff_add,clearedPrincipalSide_top _ _ _ _ (by omega : 0 < ra+5),
      show ra+5+rb-1=rb+(ra+5)-1 by omega,clearedPrincipalSide_top _ _ _ _ hkb] at h
    simpa [z,pairResidueAt,pairLaurentCoeff] using h
  refine ⟨z,hz,?_⟩
  change _ = pairResidueAt A D a b (ra+5) rb + pairResidueAt A D a b ra (rb+5) - z
  dsimp [z]
  linarith only [ha,hb]

end OddZetaFour.G46.Padic
