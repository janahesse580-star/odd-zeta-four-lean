import OddZetaFour.G46.Analysis.TransRemainders
import OddZetaFour.G46.Certificate.Analytic.FastTrans

/-! Integer Horner rounding in both directions for the table logarithm. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open private logRemainderUpper logRemainderLower from OddZetaFour.G46.Certificate.Analytic.FastTrans

private theorem horner_lower (a r c d : ℤ) (hr : 0 ≤ r) (hd : 0 < d)
    {A : ℝ} (ha : (a:ℝ) ≤ unit*A) :
    (↑(a*r/unit+c*unit/d):ℝ) ≤ unit*(A*((r:ℝ)/unit)+(c:ℝ)/d) := by
  have h₁ := int_floor_le_div (a*r) unit unit_pos_int
  have h₂ := int_floor_le_div (c*unit) d hd
  push_cast at h₁ h₂ ⊢
  have h := mul_le_mul_of_nonneg_right ha (show 0≤(r:ℝ)/unit by
    exact div_nonneg (by exact_mod_cast hr) unit_pos.le)
  simp only [div_eq_mul_inv] at h₁ h₂ h ⊢
  nlinarith only [h₁,h₂,h]

private theorem horner_upper (a r c d : ℤ) (hr : 0 ≤ r) (hd : 0 < d)
    {A : ℝ} (ha : unit*A ≤ (a:ℝ)) :
    unit*(A*((r:ℝ)/unit)+(c:ℝ)/d) ≤ (↑(ceilDiv (a*r) unit+ceilDiv (c*unit) d):ℝ) := by
  have h₁ := int_div_le_ceil (a*r) unit unit_pos_int
  have h₂ := int_div_le_ceil (c*unit) d hd
  push_cast at h₁ h₂ ⊢
  have h := mul_le_mul_of_nonneg_right ha (show 0≤(r:ℝ)/unit by
    exact div_nonneg (by exact_mod_cast hr) unit_pos.le)
  simp only [div_eq_mul_inv] at h₁ h₂ h ⊢
  nlinarith only [h₁,h₂,h]

theorem logRemainderLower_sound (r : ℤ) (hr : 0 ≤ r) (hru : r < unit) :
    (logRemainderLower r:ℝ) ≤ unit*Real.log (1+(r:ℝ)/unit) := by
  let x : ℝ := (r:ℝ)/unit
  have hx : 0 ≤ x := div_nonneg (by exact_mod_cast hr) unit_pos.le
  have hx1 : x < 1 := (div_lt_one unit_pos).2 (by exact_mod_cast hru)
  have h₀ : (↑(-unit/6:ℤ):ℝ) ≤ unit*(-1/6:ℝ) := by
    have h := int_floor_le_div (-unit) 6 (by decide)
    push_cast at h
    simpa only [←neg_div,←mul_div_assoc,mul_neg,mul_one] using h
  have h₁ := horner_lower _ r 1 5 hr (by decide) h₀
  have h₂ := horner_lower _ r (-1) 4 hr (by decide) h₁
  have h₃ := horner_lower _ r 1 3 hr (by decide) h₂
  have h₄ := horner_lower _ r (-1) 2 hr (by decide) h₃
  have h₅ := horner_lower _ r 1 1 hr (by decide) h₄
  have h₆ := horner_lower _ r 0 1 hr (by decide) h₅
  have hnum : (logRemainderLower r:ℝ) ≤
      unit*(x*(1+x*(-1/2+x*(1/3+x*(-1/4+x*(1/5+x*(-1/6))))))) := by
    convert h₆ using 1
    · norm_num [logRemainderLower]
    · dsimp [x]
      push_cast
      ring
  exact hnum.trans (mul_le_mul_of_nonneg_left (log_one_add_polynomial_bounds hx hx1).1 unit_pos.le)

theorem logRemainderUpper_sound (r : ℤ) (hr : 0 ≤ r) (hru : r < unit) :
    unit*Real.log (1+(r:ℝ)/unit) ≤ (logRemainderUpper r:ℝ) := by
  let x : ℝ := (r:ℝ)/unit
  have hx : 0 ≤ x := div_nonneg (by exact_mod_cast hr) unit_pos.le
  have hx1 : x < 1 := (div_lt_one unit_pos).2 (by exact_mod_cast hru)
  have h₀ : unit*(1/7:ℝ) ≤ (ceilDiv unit 7:ℝ) := by
    rw [←mul_div_assoc,mul_one]
    simpa using int_div_le_ceil unit 7 (by decide)
  have h₁ := horner_upper _ r (-1) 6 hr (by decide) h₀
  have h₂ := horner_upper _ r 1 5 hr (by decide) h₁
  have h₃ := horner_upper _ r (-1) 4 hr (by decide) h₂
  have h₄ := horner_upper _ r 1 3 hr (by decide) h₃
  have h₅ := horner_upper _ r (-1) 2 hr (by decide) h₄
  have h₆ := horner_upper _ r 1 1 hr (by decide) h₅
  have h₇ := horner_upper _ r 0 1 hr (by decide) h₆
  have hnum : unit*(x*(1+x*(-1/2+x*(1/3+x*(-1/4+x*(1/5+x*(-1/6+x/7))))))) ≤
      (logRemainderUpper r:ℝ) := by
    convert h₇ using 1
    · dsimp [x]
      push_cast
      ring
    · norm_num [logRemainderUpper,ceilDiv]
  exact (mul_le_mul_of_nonneg_left (log_one_add_polynomial_bounds hx hx1).2 unit_pos.le).trans hnum

end OddZetaFour.G46.Analysis
