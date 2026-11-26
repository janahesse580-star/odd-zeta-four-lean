import OddZetaFour.G46.Arithmetic.SmallReciprocalBudget
import Mathlib.Analysis.PSeries

/-! A finite collection of inverse-prime translates of a validated
small room is covered by its one frozen Hurwitz budget. -/

noncomputable section

open Set Finset

namespace OddZetaFour.G46.Arithmetic

open Certificate

private theorem shifted_inversePower_summable (x : ℝ) (hx : 1 ≤ x) (e : ℕ) (he : 1 < e) :
    Summable (fun j : ℕ => 1/(x+j)^e) := by
  have h0 := Real.summable_one_div_nat_pow.mpr he
  have h1 := (summable_nat_add_iff 1).mpr h0
  have h2 : Summable (fun j : ℕ => 1/((j : ℝ)+1)^e) := by
    simpa only [Nat.cast_add,Nat.cast_one] using h1
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ h2
  intro j
  have hj : (0 : ℝ) < (j : ℝ)+1 := by positivity
  apply one_div_le_one_div_of_le (pow_pos hj e)
  apply pow_le_pow_left₀ hj.le
  linarith

private theorem finite_inversePower_le (a : ℝ) (ha : 0 ≤ a)
    (k N e : ℕ) (hk : 0 < k) (he : 1 < e) :
    (∑ j ∈ Ico k N, 1/((j : ℝ)+a)^e) ≤ ∑' j : ℕ, 1/(a+(k : ℝ)+j)^e := by
  have hx : 1 ≤ a+(k : ℝ) := by
    have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hs := shifted_inversePower_summable (a+(k : ℝ)) hx e he
  rw [sum_Ico_eq_sum_range]
  have h (j : ℕ) :
      1/((((k+j : ℕ) : ℝ)+a)^e) = 1/(a+(k : ℝ)+j)^e := by
    rw [Nat.cast_add]
    congr 2
    ring
  simp_rw [h]
  exact Summable.sum_le_tsum _ (fun _ _ => by positivity) hs

/-- Sum the normalized integrals of any finite number of reciprocal
tiles. All dependence on the frozen room is through its two actual
affine means, within-room nonnegativity, and accepted integer data. -/
theorem small_row_reciprocal_budget {r : SmallRow} (ok : checkSmallRow r = true)
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ x ∈ Icc (endpoint r.a) (endpoint r.b), 0 ≤ f x)
    (hG : ∀ x ∈ Icc (endpoint r.a) (endpoint r.b), 0 ≤ g x)
    (hfmean : (∫ x in endpoint r.a..endpoint r.b,f x) =
      (endpoint r.b-endpoint r.a)*smallMidF r)
    (hgmean : (∫ x in endpoint r.a..endpoint r.b,g x) =
      (endpoint r.b-endpoint r.a)*smallMidG r)
    (N : ℕ) :
    (∑ k ∈ Ico (smallStartLevel r) N,
      (∫ P in 1/((k : ℝ)+endpoint r.b)..1/((k : ℝ)+endpoint r.a),
        reciprocalTileMajorant f g k P)/3220) ≤ (r.upperUnits : ℝ)/10^18 := by
  let a := endpoint r.a
  let b := endpoint r.b
  let F := smallMidF r
  let G := smallMidG r
  let s := smallStartLevel r
  have hs : 0 < s := smallStartLevel_pos r
  have h₀ : 0 ≤ a := by unfold a endpoint; positivity
  have hab : a ≤ b := (validInterval_sound (small_check_sound ok).1).2.2.le
  have hwp : 0 ≤ (b-a)/46 := by positivity
  have hFp : 0 ≤ F := by unfold F smallMidF; positivity
  have hGp : 0 ≤ G := by unfold G smallMidG; positivity
  have hstep : (∑ k ∈ Ico s N, (∫ P in 1/((k : ℝ)+b)..1/((k : ℝ)+a),
      reciprocalTileMajorant f g k P)/3220) ≤
        (b-a)/46 *
          (F*(∑ k ∈ Ico s N,1/((k : ℝ)+a)^2) +
            (F+G)*(∑ k ∈ Ico s N,1/((k : ℝ)+a)^3)/140) := by
    calc
      _ ≤ ∑ k ∈ Ico s N, (b-a)/46*(F/((k : ℝ)+a)^2+(F+G)/(140*((k : ℝ)+a)^3)) := by
        apply sum_le_sum
        intro k hk
        have hkp : (0 : ℝ) < k := by exact_mod_cast hs.trans_le (mem_Ico.mp hk).1
        exact reciprocalTile_integral_le f g k a b F G hab (by positivity) hf hg
          hF hG hfmean hgmean
      _ = _ := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        simp only [mul_add, sum_add_distrib, ← mul_sum, ← sum_mul]
        ring
  have h2 := finite_inversePower_le a h₀ s N 2 hs (by decide)
  have h3 := finite_inversePower_le a h₀ s N 3 hs (by decide)
  have hcost := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left h2 hFp)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (add_nonneg hFp hGp))
        (by norm_num : (0 : ℝ) ≤ 140)))
    hwp
  exact hstep.trans (hcost.trans (small_row_Hurwitz_budget ok))

end OddZetaFour.G46.Arithmetic
