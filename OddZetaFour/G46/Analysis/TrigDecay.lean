import OddZetaSix.SixContour

/-! A uniform fourth-cotangent-derivative bound near any half-integer
crossing. The estimates specialize the B40a argument to slope 20. -/
noncomputable section

namespace OddZetaFour.G46.Analysis

open Complex Set OddZetaSix

private theorem sin_norm_sq (w : ℂ) :
    ‖Complex.sin w‖ ^ 2 = Real.sin w.re ^ 2 + Real.sinh w.im ^ 2 := by
  have hre : (Complex.sin w).re = Real.sin w.re * Real.cosh w.im := by
    rw [Complex.sin_eq]
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  have him : (Complex.sin w).im = Real.cos w.re * Real.sinh w.im := by
    rw [Complex.sin_eq]
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  have hh := Real.cosh_sq w.im
  have ht := Real.sin_sq_add_cos_sq w.re
  linear_combination Real.sin w.re ^ 2 * hh + Real.sinh w.im ^ 2 * ht


private def sineFactor : ℝ :=
  min ((1/2)*Real.exp (-(Real.pi/80))) ((1-Real.exp (-(Real.pi/40)))/2)
private theorem sineFactor_pos : 0<sineFactor := by
  unfold sineFactor
  exact lt_min (by positivity) (div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))) (by norm_num))

private theorem sine_min (k : ℤ) (z : ℂ) (hc : |z.re-((k : ℝ) + 1/2)|≤20*|z.im|) :
    sineFactor*Real.exp (Real.pi*|z.im|)≤‖Complex.sin ((Real.pi:ℂ)*z)‖ := by
  let w := (Real.pi:ℂ)*z
  let t := Real.pi*|z.im|
  have him : w.im=Real.pi*z.im := by simp [w]
  have hre : w.re=Real.pi*z.re := by simp [w]
  have ab : |w.im|=t := by rw [him,abs_mul,abs_of_pos Real.pi_pos]
  have S := sin_norm_sq w
  change _ ≤ ‖Complex.sin w‖
  by_cases hy : |z.im|≤1/80
  · let a := Real.pi*(z.re-((k : ℝ) + 1/2))
    have lh : |a|≤Real.pi/3 := by
      unfold a; rw [abs_mul,abs_of_pos Real.pi_pos]
      nlinarith only [mul_le_mul_of_nonneg_left (hc.trans (show 20*|z.im|≤1/4 by linarith only [hy])) Real.pi_pos.le,
        Real.pi_pos]
    have H := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a) (show Real.pi/3≤Real.pi by linarith [Real.pi_pos]) lh
    rw [Real.cos_abs,Real.cos_pi_div_three] at H
    have E : w.re=(a+Real.pi/2)+(k:ℝ)*Real.pi := by
      rw [hre]; unfold a; push_cast; ring
    have W : |Real.sin w.re|=|Real.cos a| := by
      rw [E,Real.sin_add_int_mul_pi,Real.sin_add_pi_div_two,abs_mul,abs_neg_one_zpow,one_mul]
    have hs : |Real.sin w.re|≤‖Complex.sin w‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _); rw [sq_abs,S]; linarith only [sq_nonneg (Real.sinh w.im)]
    have low : 1/2≤‖Complex.sin w‖ := H.trans ((le_abs_self _).trans (W ▸ hs))
    have ht : t≤Real.pi/80 := by unfold t; nlinarith only [mul_le_mul_of_nonneg_left hy Real.pi_pos.le]
    have ex := Real.exp_le_exp.mpr (show -(Real.pi/80)+t≤0 by linarith)
    rw [Real.exp_add,Real.exp_zero] at ex
    apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos t).le).trans
    change 1/2*Real.exp (-(Real.pi/80))*Real.exp t≤_
    linarith only [ex,low]
  · have ht : Real.pi/80≤t := by unfold t; nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hy) Real.pi_pos.le]
    have low : |Real.sinh w.im|≤‖Complex.sin w‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _); rw [sq_abs,S]; linarith only [sq_nonneg (Real.sin w.re)]
    rw [Real.abs_sinh,ab,Real.sinh_eq] at low
    have e := Real.exp_le_exp.mpr (show -t≤ -(Real.pi/40)+t by linarith)
    rw [Real.exp_add] at e
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos t).le).trans
    change (1-Real.exp (-(Real.pi/40)))/2*Real.exp t ≤_
    linarith only [low,e]

def trigDecayConstant := Real.pi^5/sineFactor^5

theorem trigDecayConstant_positive : 0<trigDecayConstant :=
  div_pos (pow_pos Real.pi_pos _) (pow_pos sineFactor_pos _)

theorem halfInteger_trig_decay (k : ℤ) (z : ℂ) (hc : |z.re-((k : ℝ) + 1/2)|≤20*|z.im|) :
    ‖sixContourKernel z‖ ≤ trigDecayConstant*Real.exp (-2*Real.pi*|z.im|) := by
  let w := (Real.pi:ℂ)*z
  have him : w.im=Real.pi*z.im := by simp [w]
  have hcos_le : ‖Complex.cos w‖ ≤ Real.exp (Real.pi * |z.im|) := by
    rw [Complex.cos, norm_div]
    norm_num only [Complex.norm_ofNat]
    have h := norm_add_le (Complex.exp (w * I)) (Complex.exp (-w * I))
    simp only [Complex.norm_exp, mul_re, I_re, I_im, mul_zero, mul_one,
      zero_sub, neg_im, neg_neg, him] at h
    have h1 := Real.exp_le_exp.mpr (show Real.pi * z.im ≤ Real.pi * |z.im| by
      exact mul_le_mul_of_nonneg_left (le_abs_self z.im) Real.pi_pos.le)
    have h2 := Real.exp_le_exp.mpr (show -(Real.pi * z.im) ≤ Real.pi * |z.im| by
      have := neg_le_abs z.im; nlinarith [Real.pi_pos])
    linarith
  have hnum : ‖Complex.cos w ^ 3 + 2 * Complex.cos w‖ ≤ 3 * Real.exp (Real.pi * |z.im|) ^ 3 := by
    have htri := norm_add_le (Complex.cos w ^ 3) (2 * Complex.cos w)
    rw [Complex.norm_pow, norm_mul] at htri; norm_num only [Complex.norm_ofNat] at htri
    have he1 : 1 ≤ Real.exp (Real.pi * |z.im|) := Real.one_le_exp (by positivity)
    have h13 : Real.exp (Real.pi * |z.im|) ≤ Real.exp (Real.pi * |z.im|) ^ 3 := by
      simpa using pow_le_pow_right₀ he1 (show 1 ≤ 3 by omega)
    have hc3 : ‖Complex.cos w‖ ^ 3 ≤ Real.exp (Real.pi * |z.im|) ^ 3 :=
      pow_le_pow_left₀ (norm_nonneg _) hcos_le 3
    linarith

  have hs := sine_min k z hc
  have hspos : 0<‖Complex.sin w‖ := (mul_pos sineFactor_pos (Real.exp_pos _)).trans_le hs
  rw [sixContourKernel_eq _ (norm_pos_iff.mp hspos),norm_div,norm_mul,norm_pow]
  change ‖(Real.pi:ℂ)‖^5 * ‖Complex.cos w^3+2*Complex.cos w‖ / ‖3*Complex.sin w^5‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,norm_mul,norm_pow]
  norm_num only [Complex.norm_ofNat]
  rw [div_le_iff₀ (by positivity)]
  have hden := pow_le_pow_left₀ (mul_pos sineFactor_pos (Real.exp_pos _)).le hs 5
  have he : Real.exp (-2*Real.pi*|z.im|)*Real.exp (Real.pi*|z.im|)^5=Real.exp (Real.pi*|z.im|)^3 := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]; congr 1; ring
  have pos : 0≤trigDecayConstant*Real.exp (-2*Real.pi*|z.im|) := mul_nonneg (div_nonneg (by positivity)
    (pow_pos sineFactor_pos _).le) (Real.exp_pos _).le
  apply (mul_le_mul_of_nonneg_left hnum (by positivity : 0≤Real.pi^5)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden (by norm_num : (0:ℝ)≤3)) pos)
  unfold trigDecayConstant
  rw [mul_pow,←he]
  field_simp [sineFactor_pos.ne'] <;> norm_num

end OddZetaFour.G46.Analysis
