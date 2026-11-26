import OddZetaFour.G46.Analysis.ContourLine
import OddZetaFour.G46.Certificate.Analytic.Generated.Data
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! The corrected eighteen-knot G46 contour and its pole-free domains. -/
noncomputable section
set_option autoImplicit false
namespace OddZetaFour.G46.Analysis
open Set Complex

def contourSide (upper : Bool) : ℝ := if upper then 1 else -1

def pointAt (upper : Bool) (x y : ℝ) : ℂ :=
  (x : ℂ) + ((contourSide upper * y : ℝ) : ℂ)*Complex.I

@[simp] theorem pointAt_re (s : Bool) (x y : ℝ) : (pointAt s x y).re = x := by
  simp [pointAt]

@[simp] theorem pointAt_im (s : Bool) (x y : ℝ) : (pointAt s x y).im = contourSide s*y := by
  simp [pointAt]



open OddZetaFour.G46.Certificate.Analytic (Point)

theorem knots_length : Certificate.Analytic.Generated.knots.length = 18 := by
  decide +kernel

/-- An exact knot of the frozen witness. -/
def bendKnot (k : Fin 18) : Point :=
  Certificate.Analytic.Generated.knots[k.val]'(by rw [knots_length]; exact k.isLt)

theorem getElem?_knots_eq (k : Fin 18) :
    Certificate.Analytic.Generated.knots[k.val]? = some (bendKnot k) := by
  exact List.getElem?_eq_getElem (by rw [knots_length]; exact k.isLt)

def knotX (k : Fin 18) : ℝ := (bendKnot k).x

def knotY (k : Fin 18) : ℝ := (bendKnot k).y

private theorem knot_geometry : ∀ k : Fin 18,
    (bendKnot 0).x ≤ (bendKnot k).x ∧ 0 ≤ (bendKnot k).y ∧
      (bendKnot k).x - (bendKnot 0).x ≤ 20 * (bendKnot k).y := by
  decide +kernel

theorem knotX_ge_first (k : Fin 18) : knotX 0 ≤ knotX k := by
  unfold knotX
  exact_mod_cast (knot_geometry k).1

theorem knotY_nonneg (k : Fin 18) : 0 ≤ knotY k := by
  unfold knotY
  exact_mod_cast (knot_geometry k).2.1

theorem knot_offset_le (k : Fin 18) : knotX k-knotX 0 ≤ 20*knotY k := by
  unfold knotX knotY
  exact_mod_cast (knot_geometry k).2.2

private theorem first_knot_rat_x : (bendKnot 0).x = (222825337/250000000 : ℚ) := by
  decide +kernel

theorem knotX_first_ge : (11/20 : ℝ) ≤ knotX 0 := by
  unfold knotX
  rw [first_knot_rat_x]
  norm_num
@[simp] theorem knotY_zero : knotY 0 = 0 := by
  unfold knotY
  exact_mod_cast (by decide +kernel : (bendKnot 0).y = 0)

theorem knot_crossing_gap : 41-46*knotX 0 = (17249/125000000 : ℝ) := by
  unfold knotX
  rw [first_knot_rat_x]
  norm_num
def bendNodeX (n : ℕ) (k : Fin 18) : ℝ :=
  contourAbscissa n + 46*(n : ℝ)*(knotX k-knotX 0)

def bendNodeY (n : ℕ) (k : Fin 18) : ℝ := 46*(n : ℝ)*knotY k

def bendNode (n : ℕ) (s : Bool) (k : Fin 18) : ℂ :=
  pointAt s (bendNodeX n k) (bendNodeY n k)

def bendShift (n : ℕ) : ℝ := contourAbscissa n + (center n : ℝ)-46*(n : ℝ)*knotX 0

theorem bendShift_bounds (n : ℕ) : 1/2 ≤ bendShift n ∧ bendShift n < 3/2 := by
  have he : bendShift n =
      17249*(n : ℝ)/125000000-(anchor n : ℝ)+1/2 := by
    unfold bendShift contourAbscissa center
    push_cast
    linear_combination (n : ℝ)*knot_crossing_gap
  have h₁ : (anchor n : ℕ)*125000000 ≤ 17249*n :=
    Nat.div_mul_le_self _ _
  have h₂ : 17249*n < (anchor n+1)*125000000 := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < (125000000 : ℕ))).mp
    exact Nat.lt_succ_self (anchor n)
  have h₁' : (anchor n : ℝ)*125000000 ≤ 17249*(n : ℝ) := by exact_mod_cast h₁
  have h₂' : 17249*(n : ℝ) < ((anchor n : ℝ)+1)*125000000 := by exact_mod_cast h₂
  rw [he]
  constructor <;> linarith only [h₁',h₂']

theorem bendNodeX_center (n : ℕ) (k : Fin 18) :
    bendNodeX n k + (center n : ℝ) = 46*(n : ℝ)*knotX k+bendShift n := by
  unfold bendNodeX bendShift
  ring

theorem bendNode_zero (n : ℕ) (s : Bool) : bendNode n s 0 = contourPoint n 0 := by
  simp [bendNode,bendNodeX,bendNodeY,pointAt,contourPoint]

theorem bendNode_height_nonneg (n : ℕ) (k : Fin 18) : 0 ≤ bendNodeY n k := by
  unfold bendNodeY
  exact mul_nonneg (by positivity) (knotY_nonneg k)

theorem bendNode_offset_le (n : ℕ) (k : Fin 18) :
    |bendNodeX n k-contourAbscissa n| ≤ 20*bendNodeY n k := by
  unfold bendNodeX bendNodeY
  rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (knotX_ge_first k)))]
  calc
    _ ≤ (46*(n : ℝ))*(20*knotY k) :=
      mul_le_mul_of_nonneg_left (knot_offset_le k) (by positivity)
    _ = _ := by ring

theorem bendNode_x_in_halfplane (n : ℕ) (k : Fin 18) :
    -(18*(n : ℝ)+1) < bendNodeX n k := by
  exact (contourAbscissa_in_halfplane n).trans_le
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr (knotX_ge_first k))))

def bendDomain (n : ℕ) (s : Bool) : Set ℂ :=
  {z | -(18*(n : ℝ)+1) < z.re ∧
    |z.re-contourAbscissa n| < 1/2 + 20*contourSide s*z.im}

theorem isOpen_bendDomain (n : ℕ) (s : Bool) : IsOpen (bendDomain n s) := by
  apply IsOpen.inter
  · exact isOpen_lt continuous_const continuous_re
  · exact isOpen_lt (continuous_re.sub continuous_const).abs
      (continuous_const.add (continuous_const.mul continuous_im))

theorem convex_bendDomain (n : ℕ) (s : Bool) : Convex ℝ (bendDomain n s) := by
  intro z hz w hw a b ha hb hab
  change -(18*(n : ℝ)+1) < _ ∧ _ at hz hw ⊢
  simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul, abs_lt] at hz hw ⊢
  constructor
  · rcases eq_or_lt_of_le ha with h | h <;> rcases eq_or_lt_of_le hb with h' | h' <;>
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hz.1.le),mul_nonneg hb (sub_nonneg.mpr hw.1.le)]
  · constructor <;> rcases eq_or_lt_of_le ha with h | h <;>
      rcases eq_or_lt_of_le hb with h' | h' <;>
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hz.2.1.le),
        mul_nonneg hb (sub_nonneg.mpr hw.2.1.le),
        mul_nonneg ha (sub_nonneg.mpr hz.2.2.le),
        mul_nonneg hb (sub_nonneg.mpr hw.2.2.le)]

theorem sin_ne_zero_on_bendDomain (n : ℕ) (s : Bool) (z : ℂ)
    (hz : z ∈ bendDomain n s) : Complex.sin ((Real.pi : ℂ)*z) ≠ 0 := by
  intro h
  obtain ⟨m,hm⟩ := Complex.sin_eq_zero_iff.mp h
  have he : z = (m : ℂ) := by
    apply mul_left_cancel₀ (show (Real.pi : ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero)
    simpa only [mul_comm] using hm
  rw [he] at hz
  have hh := hz.2
  simp only [Complex.intCast_im,Complex.intCast_re,mul_zero,add_zero,contourAbscissa,abs_lt] at hh
  have hlo : (-(anchor n : ℝ)-1) < (m : ℝ) := by linarith
  have hhi : (m : ℝ) < -(anchor n : ℝ) := by linarith
  have hlo' : (-(anchor n : ℤ)-1) < m := by exact_mod_cast hlo
  have hhi' : m < -(anchor n : ℤ) := by exact_mod_cast hhi
  omega

theorem pointAt_mem_bendDomain (n : ℕ) (s : Bool) (x y : ℝ)
    (hx : -(18*(n : ℝ)+1)<x) (hy : |x-contourAbscissa n| ≤ 20*y) :
    pointAt s x y ∈ bendDomain n s := by
  change _ ∧ _
  simp only [pointAt_re,pointAt_im]
  refine ⟨hx,?_⟩
  cases s <;> norm_num [contourSide] <;> linarith

theorem bendNode_mem (n : ℕ) (s : Bool) (k : Fin 18) : bendNode n s k ∈ bendDomain n s :=
  pointAt_mem_bendDomain n s _ _ (bendNode_x_in_halfplane n k) (bendNode_offset_le n k)

theorem exists_bend_primitive (n i j : ℕ) (s : Bool) :
    ∃ F : ℂ → ℂ, ∀ z ∈ bendDomain n s,
      HasDerivAt F (contourIntegrand n i j z) z := by
  have hd : DifferentiableOn ℂ (contourIntegrand n i j) (bendDomain n s) := by
    intro z hz
    exact (contourIntegrand_analyticAt n i j z hz.1
      (sin_ne_zero_on_bendDomain n s z hz)).differentiableAt.differentiableWithinAt
  obtain ⟨F,hF⟩ := (convex_bendDomain n s).exists_forall_hasDerivWithinAt hd
  exact ⟨F,fun z hz => (hF z hz).hasDerivAt ((isOpen_bendDomain n s).mem_nhds hz)⟩

end OddZetaFour.G46.Analysis

