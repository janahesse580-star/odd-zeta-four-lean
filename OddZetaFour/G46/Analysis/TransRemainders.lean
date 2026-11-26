import OddZetaFour.G46.Analysis.LogSeriesSound
import OddZetaFour.G46.Analysis.AtanSeriesSound

/-! The signed remainders used by the table-based endpoint check. -/

namespace OddZetaFour.G46.Analysis

open Finset
open private atanTerm from OddZetaFour.G46.Analysis.AtanSeriesSound

theorem log_one_add_polynomial_bounds {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    x*(1+x*(-1/2+x*(1/3+x*(-1/4+x*(1/5+x*(-1/6)))))) ≤ Real.log (1+x) ∧
      Real.log (1+x) ≤ x*(1+x*(-1/2+x*(1/3+x*(-1/4+x*(1/5+x*(-1/6+x/7)))))) := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := -x) (by
    rwa [abs_neg,abs_of_nonneg hx])
  have hs : HasSum (fun j : ℕ => (-1:ℝ)^j*(x^(j+1)/((j:ℝ)+1))) (Real.log (1+x)) := by
    have H : HasSum (fun j : ℕ => -((-x)^(j+1)/((j:ℝ)+1))) (Real.log (1+x)) := by
      simpa only [neg_neg,sub_neg_eq_add] using h.neg
    apply H.congr
    intro s
    apply Finset.sum_congr rfl
    intro j _
    dsimp
    rw [show -x = (-1)*x by ring,mul_pow,pow_succ]
    ring
  have hm : Antitone (fun j : ℕ => x^(j+1)/((j:ℝ)+1)) := by
    intro i j hij
    apply div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx h1.le (by omega)) (by positivity)
    exact_mod_cast Nat.succ_le_succ hij
  have hlo := hm.alternating_series_le_tendsto hs.tendsto_sum_nat 3
  have hup := hm.tendsto_le_alternating_series hs.tendsto_sum_nat 3
  norm_num [Finset.sum_range_succ] at hlo hup
  constructor <;> nlinarith only [hlo,hup]

theorem arctan_polynomial_upper {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    Real.arctan x ≤ x-x^3/3+x^5/5 := by
  have H := (arctan_even_bounds hx h1 1).2
  norm_num [Finset.sum_range_succ,atanTerm] at H
  convert H using 1 <;> ring

theorem arctan_polynomial_lower {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) :
    x-x^3/3+x^5/5-x^7/7 ≤ Real.arctan x := by
  have H := (arctan_even_bounds hx h1 2).1
  norm_num [Finset.sum_range_succ,atanTerm] at H
  convert H using 1 <;> ring

end OddZetaFour.G46.Analysis
