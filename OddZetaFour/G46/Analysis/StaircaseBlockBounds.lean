import OddZetaFour.G46.Analysis.RisingRatios

/-! Uniform estimates for the two kinds of rising-factorial blocks on the G46 contour. -/
noncomputable section

namespace OddZetaFour.G46.Analysis

open OddZetaSix.B40a.Cert Real Filter
open scoped Topology

def staircaseScale (n : ℕ) : ℝ := 46 * (n : ℝ)

def staircaseBlockError (D η : ℝ) : ℝ :=
  10 * D * Real.pi * η + 40 / η + 10 * (601 + Real.log D)

private theorem block_step_error (m : ℕ) {D θ η B : ℝ} (hD : 0 < D) (hη : 0 < η)
    (hm : (m : ℝ) ≤ D) (ht : |θ| ≤ B/D) :
    m*((|θ|+1/D)/η) ≤ (B+1)/η := by
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hη.le
  calc
    (m : ℝ)*(|θ|+1/D) ≤ D*(|θ|+1/D) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ ≤ D*(B/D+1/D) := mul_le_mul_of_nonneg_left (add_le_add ht le_rfl) hD.le
    _ = B+1 := by field_simp [hD.ne']

theorem staircase_rise_bound (m : ℕ) (q : ℚ) (z : ℂ)
    (D a y θ w η : ℝ) (hD : 0 < D) (hy : 0 ≤ y)
    (hw : 0 < w) (hw₁ : w ≤ 1) (hm : (m : ℝ) = D*w)
    (ht : |θ| ≤ 3/D) (hη : 0 < η)
    (hre : z.re+(q : ℝ) = D*(a+θ)) (him : |z.im| = D*y) :
    riseRatio m q z ≤
      Real.exp (D*blockField a y w+D*Real.pi*η+4/η) := by
  rw [rise_eq m q z D a y θ hD hre him]
  apply (normalized_upper m D a y θ w η hD hy hw hm hη).trans
  apply Real.exp_le_exp.mpr
  have ht' := block_step_error m hD hη (hm.trans_le (mul_le_of_le_one_right hD.le hw₁)) ht
  linarith only [ht']

theorem staircase_pole_bound (m : ℕ) (q : ℚ) (z : ℂ) (D a y θ w : ℝ)
    (hD : 46 ≤ D) (hy : 0 ≤ y) (hw : 0 < w) (hw₁ : w ≤ 1)
    (hm : (m : ℝ) = D*w) (ha : 1/20 ≤ a) (ht : |θ| ≤ 2/D)
    (hre : z.re+(q : ℝ) = D*(a+θ)) (him : |z.im| = D*y) :
    poleRatio m q z ≤ Real.exp (-D*blockField a y w+601+Real.log D) := by
  have hD₀ : 0 < D := by linarith
  have hsmall : 2/D ≤ (2 : ℝ)/46 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hD
  have hθ := (neg_abs_le θ).trans' (neg_le_neg (ht.trans hsmall))
  have haθ : (1/200 : ℝ) ≤ a+θ := by linarith only [ha,hθ]
  have hmpos : (0 : ℝ) < m := hm ▸ mul_pos hD₀ hw
  have hm₁ : (1 : ℝ) ≤ m := by
    exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_pos.mp hmpos : 0 < m))
  have hmD := hm.trans_le (mul_le_of_le_one_right hD₀.le hw₁)
  have he : 1 ≤ z.re+(q : ℝ)+m := by
    rw [hre]
    linarith only [hm₁,mul_nonneg hD₀.le (show 0 ≤ a+θ by linarith only [haθ])]
  apply (pole_le m q z D a y θ hD₀ hre him he).trans
  apply (normalized_inverse m D a y θ w (1/200) hD₀ hy hw hm
    (by norm_num) (by linarith only [ha]) haθ).trans
  apply Real.exp_le_exp.mpr
  have ht' := block_step_error m hD₀ (by norm_num : (0 : ℝ) < 1/200) hmD ht
  have hlog := Real.log_le_log hmpos hmD
  have ht600 : ↑m * ((|θ| + 1/D)/(1/200)) ≤ (600:ℝ) :=
    ht'.trans_eq (by norm_num)
  linarith only [ht600,hlog]

theorem staircaseScale_tendsto : Tendsto staircaseScale atTop atTop :=
  Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 46) tendsto_natCast_atTop_atTop

theorem const_log_over_staircaseScale (A B : ℝ) :
    Tendsto (fun n => (A+B*Real.log (staircaseScale n))/staircaseScale n) atTop (𝓝 0) := by
  have h₁ := (tendsto_const_nhds (x := A)).div_atTop staircaseScale_tendsto
  have h₂ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp staircaseScale_tendsto
  convert h₁.add (h₂.const_mul B) using 1
  · funext n
    simp only [Function.comp_apply,id_eq]
    ring
  · simp

end OddZetaFour.G46.Analysis

