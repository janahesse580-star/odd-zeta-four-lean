import OddZetaFour.G46.Certificate.Analytic.FastGeometry
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

/-! Real soundness of the frozen integer parabola maximum test. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open Set

theorem chord_ceil_upper_real (a b : ℤ) (hb : 0 < b) :
    (a : ℝ) / b ≤ (ceilDiv a b : ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb : 0 < (b : ℝ))).mpr
  have h := Int.ediv_mul_le (-a) hb.ne'
  have hn : a ≤ ceilDiv a b * b := by
    unfold ceilDiv
    rw [neg_mul]
    omega
  exact_mod_cast hn

private theorem endpoint_parabola (a b m t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) (hm : 0 ≤ m) (hgap : m ≤ 2*|a-b|) :
    (1-t)*a+t*b+(1-t)*t*m/2 ≤ max a b := by
  by_cases hab : a ≤ b
  · rw [max_eq_right hab]
    have h : m/2 ≤ b-a := by
      rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hgap
      linarith
    have ht := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ m/2)
    have hmul := mul_le_mul_of_nonneg_left (ht.trans (by simpa using h))
      (sub_nonneg.mpr h1)
    nlinarith only [hmul]
  · have hba : b ≤ a := le_of_not_ge hab
    rw [max_eq_left hba]
    have h : m/2 ≤ a-b := by
      rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hgap
      linarith
    have ht := mul_le_mul_of_nonneg_right (show 1-t ≤ 1 by linarith)
      (by positivity : 0 ≤ m/2)
    have hmul := mul_le_mul_of_nonneg_left (ht.trans (by simpa using h)) h0
    nlinarith only [hmul]

theorem chordUpper_real (a b lower : ℤ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1-t)*(a:ℝ)+t*(b:ℝ)+(1-t)*t*(max 0 (-(lower:ℝ)))/2 ≤
      (chordUpper a b lower : ℝ) := by
  let m : ℤ := max 0 (-lower)
  have hm0 : (0 : ℤ) ≤ m := le_max_left _ _
  have hmR : (m : ℝ) = max 0 (-(lower:ℝ)) := by
    unfold m
    push_cast
    rfl
  rw [←hmR]
  change (1-t)*(a:ℝ)+t*(b:ℝ)+(1-t)*t*(m:ℝ)/2 ≤
    (((if m = 0 ∨ 2*((a-b).natAbs : ℤ) ≥ m then max a b
      else a+ceilDiv ((m+2*(b-a))^2) (8*m)) : ℤ) : ℝ)
  split_ifs with h
  · have hmr : (0:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm0
    rw [show ((max a b : ℤ):ℝ)=max (a:ℝ) (b:ℝ) from Int.cast_max]
    apply endpoint_parabola (a:ℝ) (b:ℝ) (m:ℝ) t h0 h1 hmr
    rcases h with h | h
    · simp [h]
    · have h' : m ≤ 2*|a-b| := by
        simpa only [Int.natCast_natAbs] using h
      exact_mod_cast h'
  · have hm : 0 < m := lt_of_le_of_ne hm0 (fun hm => h (Or.inl hm.symm))
    have hmr : (0:ℝ) < m := by exact_mod_cast hm
    rw [Int.cast_add]
    have H := chord_ceil_upper_real ((m+2*(b-a))^2) (8*m) (by omega)
    push_cast at H
    refine (show _ ≤ (a:ℝ)+((m:ℝ)+2*((b:ℝ)-a))^2/(8*(m:ℝ)) from ?_).trans
      (add_le_add_right H (a:ℝ))
    have hden : 0 < 8*(m:ℝ) := by positivity
    apply (sub_le_iff_le_add').mp
    apply (le_div_iff₀ hden).mpr
    nlinarith only [sq_nonneg (2*(m:ℝ)*t-((m:ℝ)+2*((b:ℝ)-a)))]

/-- An affine segment with checked endpoint bounds and lower curvature
satisfies the exact (not symmetrized) integer panel maximum. -/
theorem checked_parabola_bound (f : ℝ → ℝ) (a b lower cap : ℤ)
    (hA : f 0 ≤ (a:ℝ)/unit) (hB : f 1 ≤ (b:ℝ)/unit)
    (hConv : ConvexOn ℝ (Icc 0 1)
      (fun t => f t + (max 0 (-(lower:ℝ)))/(unit:ℝ)*t^2/2))
    (hCheck : checkBoundedPanel a b lower cap = true)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    f t ≤ (cap:ℝ)/unit := by
  have hunit : (0 : ℝ) < unit := by norm_num [unit]
  have h := hConv.2 (show (0:ℝ) ∈ Icc 0 1 by norm_num)
    (show (1:ℝ) ∈ Icc 0 1 by norm_num)
    (sub_nonneg.mpr ht.2) ht.1 (show 1-t+t=1 by ring)
  simp only [smul_eq_mul, mul_zero, one_mul, zero_add, zero_pow (by decide : (2:ℕ) ≠ 0),
    one_pow, add_zero, mul_one] at h
  have he := add_le_add (mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hB ht.1)
  have ch := chordUpper_real a b lower ht.1 ht.2
  have chk : chordUpper a b lower ≤ cap := of_decide_eq_true hCheck
  have chkr : (chordUpper a b lower : ℝ) ≤ cap := by exact_mod_cast chk
  apply (le_div_iff₀ hunit).mpr
  have H := mul_le_mul_of_nonneg_right h hunit.le
  have E := mul_le_mul_of_nonneg_right he hunit.le
  field_simp [hunit.ne'] at H E
  nlinarith only [H,E,ch,chkr]

end OddZetaFour.G46.Analysis
