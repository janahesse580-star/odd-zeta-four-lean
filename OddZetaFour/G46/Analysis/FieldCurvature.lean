import OddZetaFour.G46.Analysis.FixedCircleField
import OddZetaFour.G46.Analysis.PhaseCurvature
import OddZetaFour.G46.Analysis.QuadraticConvexity

/-! Couple the phase and clipped-circle curvature bounds for the exact
fixed-point panel checker. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Set Certificate.Analytic
open private spanX spanY from OddZetaFour.G46.Analysis.PhaseCurvature

private theorem coordinate_real (p q : IntPoint) (t : ℝ) :
    (segment (pointComplex p) (pointComplex q) t).re = spanX p q t/curveUnit := by
  simp [segment,Complex.real_smul,Complex.mul_re,pointRealX,spanX]
  ring

private theorem coordinate_imag (p q : IntPoint) (t : ℝ) :
    (segment (pointComplex p) (pointComplex q) t).im = spanY p q t/curveUnit := by
  simp [segment,Complex.real_smul,Complex.mul_im,pointRealY,spanY]
  ring

theorem checked_curvature_convex (cs : List FastCircle) (p q : IntPoint) (lower : ℤ)
    (hp : 0≤p.y) (h : checkSecond cs p q lower=true)
    (hCircle : ConvexOn ℝ (Icc 0 1) (fun t =>
      fixedCircleField cs ((segment (pointComplex p) (pointComplex q) t)^2) -
        (fastCircleSecond cs p q:ℝ)/(unit:ℝ)*t^2/2)) :
    ConvexOn ℝ (Icc 0 1) (fun t =>
      phase (segment (pointComplex p) (pointComplex q) t) +
        fixedCircleField cs ((segment (pointComplex p) (pointComplex q) t)^2) +
          max 0 (-(lower:ℝ))/(unit:ℝ)*t^2/2) := by
  simp only [checkSecond, Bool.and_eq_true, decide_eq_true_eq, fastSecond] at h
  obtain ⟨hY,hS⟩ := h
  cases hpq : fastPhaseSecond p q with
  | none => simp [hpq] at hS
  | some L =>
    have hL : lower ≤ L+fastCircleSecond cs p q := by simpa [hpq] using hS
    have hu : 0<(unit:ℝ) := by norm_num [unit]
    have H := (fastPhaseSecond_convex p q L hp hY hpq).add hCircle
    let F := fun t : ℝ => phase (segment (pointComplex p) (pointComplex q) t) +
        fixedCircleField cs ((segment (pointComplex p) (pointComplex q) t)^2)
    let B := (L:ℝ)/(unit:ℝ)+(fastCircleSecond cs p q:ℝ)/(unit:ℝ)
    have HH : ConvexOn ℝ (Icc 0 1) (fun t => F t - B*t^2/2) := by
      apply H.congr
      intro t ht
      have hy : 0≤spanY p q t/(curveUnit:ℝ) := by
        have hpR : 0≤(p.y:ℝ) := by exact_mod_cast hp
        have hY' : 0≤(q.y:ℝ)-p.y := sub_nonneg.mpr (by exact_mod_cast hY.le)
        have ht0 := ht.1
        unfold spanY
        exact div_nonneg (add_nonneg hpR (mul_nonneg hY' ht0)) (by norm_num [curveUnit])
      simp only [F, B, Pi.add_apply]
      rw [phase_of_im_nonneg _ (by rwa [coordinate_imag]),coordinate_real,coordinate_imag]
      ring
    have hB : -(max 0 (-(lower:ℝ)))/(unit:ℝ)≤B := by
      unfold B
      rw [←add_div]
      apply div_le_div_of_nonneg_right _ hu.le
      calc
        _ ≤ (lower:ℝ) := by linarith only [le_max_right (0:ℝ) (-(lower:ℝ))]
        _ ≤ _ := by exact_mod_cast hL
    apply (quadraticConvex_weaken HH hB).congr
    intro t _
    ring

end OddZetaFour.G46.Analysis
