import OddZetaFour.G46.Arithmetic.HighTailRate
import OddZetaFour.G46.Arithmetic.LargePrimeSupport
import OddZetaFour.G46.Arithmetic.WeightedPNT

/-! The actual arithmetic rate on the portion of the high band above 54,
where the moment matrix has no nonintegral monomial slots. -/

noncomputable section

open Finset Filter OddZetaSix
open scoped Interval

namespace OddZetaFour.G46.Arithmetic

private theorem padicValRat_prod_nonzero {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (f : ι → ℚ) (hne : ∀ i ∈ s, f i ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hne j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi,
      padicValRat.mul (hne i (mem_insert_self i s)) (prod_ne_zero_iff.mpr hs), ih hs]

theorem basisFactor_padicValRat (n p : ℕ) [Fact p.Prime] (hp2 : 2 < p) :
    padicValRat p (basisFactor n) =
      -(2 * ∑ i ∈ range (70*n), (padicValNat p (2*i).factorial : ℤ)) := by
  have htwo : padicValRat p (2 : ℚ) = 0 := by
    have hv : padicValNat p 2 = 0 :=
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hp2)
    simpa only [Nat.cast_ofNat, hv, Nat.cast_zero] using (padicValRat_of_nat (p := p) 2).symm
  have hterm (i : Fin (fourRank n)) : padicValRat p (B40a.squareScaling i) =
      -(padicValNat p (2*i.val).factorial : ℤ) := by
    unfold B40a.squareScaling
    split_ifs with hi
    · simp [hi]
    · rw [padicValRat.div (by norm_num) (by positivity), htwo,
        ← padicValRat_of_nat, zero_sub]
  rw [basisFactor, padicValRat.pow, padicValRat_prod_nonzero (univ : Finset (Fin (fourRank n))) (fun i => B40a.squareScaling i.val) (fun i _ =>
    B40a.squareScaling_ne_zero i), Finset.sum_congr rfl (fun i _ => hterm i),
    Finset.sum_neg_distrib,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => (padicValNat p (2*i).factorial : ℤ)) (fourRank n)]
  unfold fourRank
  ring

theorem signedPrimeExponent_le_factorial_of_gt54 (n p : ℕ) [Fact p.Prime]
    (hn : 0 < n) (hp : 54*n < p) :
    signedPrimeExponent n p ≤ (n : ℝ) * factorialTailWeight ((p : ℝ) / n) := by
  have hb := basisFactor_padicValRat n p (by omega)
  have hb0 : padicValRat p (basisFactor n) ≤ 0 := by
    rw [hb]
    exact neg_nonpos.mpr (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => by positivity))
  have hpow (m : Fin 4 →₀ ℕ) : ValAtLeast p 0 ((Hpow n).det.coeff m) :=
    (ratValAtLeast_intCast_iff (a := 0)).mp (by simpa using Hpow_gauss_of_large_prime n p hp m)
  have hcontent : padicValRat p (basisFactor n) ≤ padicValRat p (content n) := by
    apply content_padicValRat_ge_of_coeff n p _ hb0
    simpa only [add_zero] using Hpoly_coeff_bound_of_Hpow n p 0 hpow
  have hs : 140*n ≤ p*p := by
    have hmul := Nat.mul_le_mul hp.le hp.le
    have hn2 := Nat.le_mul_self n
    calc
      140*n ≤ 2916*n := by omega
      _ ≤ 2916*(n*n) := Nat.mul_le_mul_left _ hn2
      _ = (54*n)*(54*n) := by ring
      _ ≤ p*p := hmul
  have hNat := factorial_basis_cost_le n p (by omega) hs
  have hR : (0 : ℝ) < n := by exact_mod_cast hn
  calc
    signedPrimeExponent n p ≤ -(padicValRat p (basisFactor n) : ℝ) := by
      apply neg_le_neg
      exact_mod_cast hcontent
    _ = 2 * (∑ i ∈ range (70*n), (padicValNat p (2*i).factorial : ℝ)) := by
      rw [hb]
      push_cast
      simp only [← padicValRat_of_nat, Int.cast_natCast]
      ring
    _ ≤ ∑ j ∈ range 3, ((140*n-(j+1)*p : ℕ) : ℝ) := by exact_mod_cast hNat
    _ = (n : ℝ) * factorialTailWeight ((p : ℝ) / n) := by
      unfold factorialTailWeight
      rw [mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : (j+1)*p ≤ 140*n
      · have h : (j+1 : ℕ) * (p : ℝ) ≤ 140*(n : ℝ) := by exact_mod_cast hj
        have h' : (j+1 : ℕ) * ((p : ℝ)/n) ≤ 140 := by
          rw [← mul_div_assoc]
          exact (div_le_iff₀ hR).mpr h
        rw [Nat.cast_sub hj, max_eq_right (sub_nonneg.mpr h')]
        push_cast
        field_simp [hR.ne']
      · have hnj : 140*n ≤ (j+1)*p := Nat.le_of_not_ge hj
        have h : 140*(n : ℝ) ≤ (j+1 : ℕ) * (p : ℝ) := by exact_mod_cast hnj
        have h' : 140 ≤ (j+1 : ℕ) * ((p : ℝ)/n) := by
          rw [← mul_div_assoc]
          exact (le_div_iff₀ hR).mpr h
        rw [Nat.sub_eq_zero_of_le hnj, max_eq_left (sub_nonpos.mpr h'), Nat.cast_zero, mul_zero]

theorem factorialTailWeight_continuous : Continuous factorialTailWeight := by
  unfold factorialTailWeight
  exact continuous_finsetSum _ (fun i _ =>
    continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id)))

theorem factorialTailWeight_integral_54 :
    (∫ x in (54 : ℝ)..140, factorialTailWeight x) = 3954 := by
  have h₁ (x : ℝ) (hx : x ∈ Set.uIcc (54 : ℝ) 70) :
      factorialTailWeight x = -3*x+280 := by
    rw [Set.uIcc_of_le (by norm_num : (54 : ℝ) ≤ 70)] at hx
    have hx1 : 0 ≤ 140-x := by linarith [hx.2]
    have hx2 : 0 ≤ 140-2*x := by linarith [hx.2]
    have hx3 : 140-3*x ≤ 0 := by linarith [hx.1]
    norm_num [factorialTailWeight, Finset.sum_range_succ, max_eq_right hx1,
      max_eq_right hx2, max_eq_left hx3]
    ring
  have h₂ (x : ℝ) (hx : x ∈ Set.uIcc (70 : ℝ) 140) :
      factorialTailWeight x = -x+140 := by
    rw [Set.uIcc_of_le (by norm_num : (70 : ℝ) ≤ 140)] at hx
    have hx1 : 0 ≤ 140-x := by linarith [hx.2]
    have hx2 : 140-2*x ≤ 0 := by linarith [hx.1]
    have hx3 : 140-3*x ≤ 0 := by linarith [hx.1]
    norm_num [factorialTailWeight, Finset.sum_range_succ, max_eq_right hx1,
      max_eq_left hx2, max_eq_left hx3]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (factorialTailWeight_continuous.intervalIntegrable 54 70)
    (factorialTailWeight_continuous.intervalIntegrable 70 140),
    intervalIntegral.integral_congr h₁, intervalIntegral.integral_congr h₂]
  simp only [show ∀ x : ℝ, -x + 140 = (-1)*x+140 by intro x; ring, integral_affine_exact]
  norm_num

theorem largePrimeTail_rate (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, scaledCost n 54 140 ≤ 3954/3220 + δ := by
  have h := scaledCost_rate_of_majorant 54 140 (by norm_num) (by norm_num)
    factorialTailWeight factorialTailWeight_continuous.continuousOn 0
    (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      intro p hp
      have hp' := (mem_scaledPrimes (by norm_num : (0 : ℝ) ≤ 140)).mp hp
      let : Fact p.Prime := ⟨hp'.1⟩
      have hp54 : 54*n < p := by exact_mod_cast hp'.2.1
      rw [add_zero]
      exact signedPrimeExponent_le_factorial_of_gt54 n p hn hp54)
    hδ
  simpa only [factorialTailWeight_integral_54] using h

end OddZetaFour.G46.Arithmetic

