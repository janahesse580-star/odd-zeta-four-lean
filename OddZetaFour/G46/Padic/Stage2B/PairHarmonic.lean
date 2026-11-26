import OddZetaFour.G46.Padic.Stage2B.ConcretePair

/-! Fourth Hasse values of the paired principal part at ordinary sample points. -/

noncomputable section
open Polynomial Finset OddZetaSix

namespace OddZetaFour.G46.Padic

theorem localQuotient_cancel_common (A D B : ℚ[X]) (hD : D.coeff 0 ≠ 0)
    (hB : B.coeff 0 ≠ 0) (j : ℕ) :
    localQuotient (A*B) (D*B) j = localQuotient A D j := by
  let T := truncSeries (j+1) (localQuotient A D)
  have hQ : X^(j+1) ∣ A-D*T := truncSeries_localQuotient_congruence A D hD (j+1)
  have ht : X^(j+1) ∣ A*B-(D*B)*T := by
    have h : A*B-(D*B)*T = (A-D*T)*B := by ring
    rw [h]
    exact dvd_mul_of_dvd_left hQ _
  have hn : (D*B).coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,eval_mul,← coeff_zero_eq_eval_zero,← coeff_zero_eq_eval_zero]
    exact mul_ne_zero hD hB
  rw [localQuotient_eq_coeff_of_congruence _ _ _ hn (j+1) ht j (by omega)]
  exact (truncSeries_coeff _ _ _).trans (ite_eq_left (by omega))

theorem localQuotient_sum {ι : Type*} (A : ι → ℚ[X]) (D : ℚ[X]) (j : ℕ)
    (s : Finset ι) : localQuotient (∑ i ∈ s,A i) D j = ∑ i ∈ s, localQuotient (A i) D j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := localQuotient_add 0 0 D j
    rw [add_zero] at h
    linarith only [h]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha,localQuotient_add,ih]

theorem localQuotient_inverse_power_four (d : ℚ) (ell : ℕ) (hd : d ≠ 0) (he : ell ≤ 10) :
    localQuotient 1 ((X+C d)^ell) 4 = ((ell+3).choose 4 : ℚ) / d^(ell+4) := by
  let B : ℚ[X] := (X+C d)^ell
  change localQuotient 1 B 4 = _
  simp only [localQuotient.eq_def 1 B 4,localQuotient.eq_def 1 B 3,localQuotient.eq_def 1 B 2,
    localQuotient.eq_def 1 B 1,localQuotient.eq_def 1 B 0,Fin.sum_univ_succ,Fin.sum_univ_zero,
    Fin.val_zero,Fin.val_succ]
  dsimp only [B]
  interval_cases ell <;>
    norm_num [coeff_X_add_C_pow, coeff_one, coeff_X, Nat.choose, hd] <;> field_simp [hd] <;> ring

theorem taylor_sub_at (u a : ℚ) : taylor u (X-C a) = X+C (u-a) := by
  simp only [sub_eq_add_neg,← C_neg,map_add,taylor_X,taylor_C,add_assoc,C_add]

private theorem taylor_pair_term_four (u a b : ℚ) (ra rb : ℕ) (i : Fin ra) (hra : ra ≤ 10)
    (ha : u ≠ a) (hb : u ≠ b) (c : ℚ) :
    localQuotient
      (taylor u (C c * ((X-C a)^(ra-1-i.val) * (X-C b)^rb)))
      (taylor u ((X-C a)^ra*(X-C b)^rb)) 4 =
    c * (((i.val+1+3).choose 4 : ℚ)/(u-a)^(i.val+1+4)) := by
  let D := taylor u ((X-C a)^(i.val+1))
  let B := taylor u ((X-C a)^(ra-1-i.val)*(X-C b)^rb)
  have hd : taylor u ((X-C a)^ra*(X-C b)^rb) = D*B := by
    dsimp only [D,B]
    have hi := i.isLt
    rw [← taylor_mul, ← mul_assoc, ← pow_add, show i.val+1+(ra-1-i.val)=ra by omega]
  have hD : D.coeff 0 ≠ 0 := by
    simp only [D,taylor_coeff_zero,eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (sub_ne_zero.mpr ha)
  have hB : B.coeff 0 ≠ 0 := by
    simp only [B,taylor_coeff_zero,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr ha)) (pow_ne_zero _ (sub_ne_zero.mpr hb))
  rw [hd,taylor_mul,taylor_C,localQuotient_C_mul]
  change c*localQuotient B (D*B) 4 = _
  congr 1
  have hq := localQuotient_cancel_common 1 D B hD hB 4
  rw [one_mul] at hq
  rw [hq]
  dsimp only [D]
  rw [taylor_pow,taylor_sub_at]
  exact localQuotient_inverse_power_four _ _ (sub_ne_zero.mpr ha) (by have := i.isLt; omega)

def principalHasseFour (u a : ℚ) (ra : ℕ) (v : Fin ra → ℚ) : ℚ :=
  ∑ i : Fin ra, v i * (((i.val+1+3).choose 4 : ℚ)/(u-a)^(i.val+1+4))

theorem paired_principal_HasseFour (u a b : ℚ) (ra rb : ℕ) (v : Fin ra → ℚ) (w : Fin rb → ℚ)
    (hra : ra ≤ 10) (hrb : rb ≤ 10) (ha : u ≠ a) (hb : u ≠ b) :
    localQuotient (taylor u (clearedPrincipalSide a b ra rb v + clearedPrincipalSide b a rb ra w))
      (taylor u ((X-C a)^ra*(X-C b)^rb)) 4 =
    principalHasseFour u a ra v + principalHasseFour u b rb w := by
  rw [map_add,localQuotient_add]
  simp only [clearedPrincipalSide,map_sum,localQuotient_sum,principalHasseFour]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => taylor_pair_term_four u a b ra rb i hra ha hb (v i)
  · rw [mul_comm ((X-C a)^ra)]
    exact Finset.sum_congr rfl fun i _ => taylor_pair_term_four u b a rb ra i hrb hb ha (w i)

theorem localQuotient_integral {S : Subring ℚ} {A D : ℚ[X]} (ha : PolyInSubring S A)
    (hd : PolyInSubring S D) (hdu : (D.coeff 0)⁻¹ ∈ S) : ∀ j, localQuotient A D j ∈ S := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      rw [localQuotient.eq_def,div_eq_mul_inv]
      exact S.mul_mem (S.sub_mem (ha j) (S.sum_mem fun i _ => S.mul_mem (hd _) (ih i.val i.isLt))) hdu

theorem paired_principal_HasseFour_integral (p : ℕ) [Fact p.Prime]
    (u a b : ℚ) (ra rb : ℕ) (v : Fin ra → ℚ) (w : Fin rb → ℚ)
    (hra : ra ≤ 10) (hrb : rb ≤ 10) (ha : u ≠ a) (hb : u ≠ b)
    (hu : u ∈ sixGateIntegralRing p) (hai : a ∈ sixGateIntegralRing p)
    (hbi : b ∈ sixGateIntegralRing p) (hUa : (u-a)⁻¹ ∈ sixGateIntegralRing p)
    (hUb : (u-b)⁻¹ ∈ sixGateIntegralRing p)
    (hV : PolyInSubring (sixGateIntegralRing p)
      (clearedPrincipalSide a b ra rb v + clearedPrincipalSide b a rb ra w)) :
    principalHasseFour u a ra v + principalHasseFour u b rb w ∈ sixGateIntegralRing p := by
  let S := sixGateIntegralRing p
  rw [← paired_principal_HasseFour u a b ra rb v w hra hrb ha hb]
  have hM : PolyInSubring S ((X-C a)^ra*(X-C b)^rb) :=
    polyInSubring_mul (polyInSubring_pow (polyInSubring_sub polyInSubring_X (polyInSubring_C hai)) ra)
      (polyInSubring_pow (polyInSubring_sub polyInSubring_X (polyInSubring_C hbi)) rb)
  apply localQuotient_integral (polyInSubring_taylor hV hu) (polyInSubring_taylor hM hu)
  simp only [taylor_coeff_zero,eval_mul,eval_pow,eval_sub,eval_X,eval_C,mul_inv_rev,← inv_pow]
  exact S.mul_mem (S.pow_mem hUb rb) (S.pow_mem hUa ra)

theorem pairLaurentCoeff_C_mul (A D : ℚ[X]) (a b : ℚ) (ra rb : ℕ) (i : Fin ra) (c : ℚ) :
    pairLaurentCoeff (C c*A) D a b ra rb i = c*pairLaurentCoeff A D a b ra rb i := by
  simp only [pairLaurentCoeff,taylor_mul,taylor_C,localQuotient_C_mul]

theorem ordinary_sample_difference_unit (p : ℕ) [Fact p.Prime] (u a : ℤ)
    (ha : ¬ (p : ℤ) ∣ u-a) : ((u : ℚ)-(a : ℚ))⁻¹ ∈ sixGateIntegralRing p := by
  have h0 : u-a ≠ 0 := by
    intro h
    exact ha (h.symm ▸ dvd_zero (p : ℤ))
  have hq : (((u-a : ℤ) : ℚ)) ≠ 0 := by exact_mod_cast h0
  have hv : padicValRat p ((u-a : ℤ) : ℚ) = 0 := by
    rw [padicValRat.of_int,padicValInt.eq_zero_of_not_dvd ha]
    rfl
  simpa only [Int.cast_sub] using sixGateIntegralRing_inv_of_unit p _ hq hv

/-- At a sample point ordinary in the common residue class, the fourth
Hasse values of the two actual principal parts sum to a multiple of p^6. -/
theorem frozen_pair_HasseFour_prime_pow_six (n k l : ℕ) [hp : Fact (windowPrime n).Prime]
    (hk : k ∈ kernelPoleSet n) (hl : l ∈ kernelPoleSet n) (hne : k ≠ l)
    (hsepa : ∀ t ∈ ((kernelPoleSet n).erase k).erase l, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-k)
    (hsepb : ∀ t ∈ ((kernelPoleSet n).erase l).erase k, ¬ (windowPrime n : ℤ) ∣ (t : ℤ)-l)
    (f g : ℚ[X]) (hf : PolyInSubring (sixGateIntegralRing (windowPrime n)) f)
    (hg : PolyInSubring (sixGateIntegralRing (windowPrime n)) g) (u : ℚ)
    (hu : u ∈ sixGateIntegralRing (windowPrime n))
    (ha : u ≠ -(k : ℚ)) (hb : u ≠ -(l : ℚ))
    (hUa : (u-(-(k : ℚ)))⁻¹ ∈ sixGateIntegralRing (windowPrime n))
    (hUb : (u-(-(l : ℚ)))⁻¹ ∈ sixGateIntegralRing (windowPrime n)) :
    ∃ y : ℚ, y ∈ sixGateIntegralRing (windowPrime n) ∧
      principalHasseFour u (-(k : ℚ)) (poleOrder n k)
          (fun i => localPrincipal n k (i.val+1) f g) +
        principalHasseFour u (-(l : ℚ)) (poleOrder n l)
          (fun i => localPrincipal n l (i.val+1) f g) = (windowPrime n : ℚ)^6*y := by
  let p := windowPrime n
  let a := -(k : ℚ)
  let b := -(l : ℚ)
  let mk := poleOrder n k
  let ml := poleOrder n l
  let A := pairTestNumerator n (normalization n / (p : ℚ)^6) f g
  let D := pairFarFactor n k l
  let v := pairLaurentCoeff A D a b mk ml
  let w := pairLaurentCoeff A D b a ml mk
  have hpk : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hn : normalization n = (p : ℚ)^6*(normalization n/(p : ℚ)^6) := by field_simp
  have hAa : pairTestNumerator n (normalization n) f g = C ((p : ℚ)^6)*A := by
    rw [hn,pairTestNumerator,C_mul]
    simp only [A,pairTestNumerator,mul_assoc]
  have hal (i : Fin mk) : localPrincipal n k (i.val+1) f g = (p : ℚ)^6*v i := by
    rw [localPrincipal_pairLaurentCoeff n k l hk hl hne f g i,hAa,pairLaurentCoeff_C_mul]
  have hbl (i : Fin ml) : localPrincipal n l (i.val+1) f g = (p : ℚ)^6*w i := by
    rw [localPrincipal_pairLaurentCoeff n l k hl hk hne.symm f g i,hAa,
      pairFarFactor_comm n l k,pairLaurentCoeff_C_mul]
  have hV : PolyInSubring (sixGateIntegralRing p)
      (clearedPrincipalSide a b mk ml v + clearedPrincipalSide b a ml mk w) :=
    normalized_collision_numerator_integral n k l hne hsepa hsepb f g hf hg
  have hm (t : ℕ) : poleOrder n t ≤ 10 := by
    rw [← kernelPoleOrder_eq_poleOrder]
    exact kernel_pole_order_le n t
  refine ⟨principalHasseFour u a mk v + principalHasseFour u b ml w,
    paired_principal_HasseFour_integral p u a b mk ml v w (hm k) (hm l) ha hb hu
      ((sixGateIntegralRing p).neg_mem (natCast_mem _ k))
      ((sixGateIntegralRing p).neg_mem (natCast_mem _ l)) hUa hUb hV,?_⟩
  change principalHasseFour u a mk _ + principalHasseFour u b ml _ = _
  simp only [principalHasseFour,hal,hbl,mul_assoc,← Finset.mul_sum,mul_add,p]

end OddZetaFour.G46.Padic
