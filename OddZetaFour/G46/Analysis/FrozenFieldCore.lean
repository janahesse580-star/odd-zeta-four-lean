import OddZetaFour.G46.Analysis.ContourFieldBound
import OddZetaFour.G46.Analysis.FieldCurvature
import OddZetaFour.G46.Analysis.FrozenCircleBinding
import OddZetaFour.G46.Analysis.FrozenTail

/-! Assemble the analytic field from endpoint soundness, Hessian checks,
and the strictly decreasing part of the ray. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Set Certificate.Analytic
open Certificate.Analytic.Stage1B (fullCertificateChecked)
open OddZetaSix.B40a.Cert (sampleZ)

def frozenField (z : ℂ) : ℝ := phase z+(140/46)*potential (z^2)

private theorem frozenField_conj (z : ℂ) : frozenField (star z)=frozenField z := by
  simp only [frozenField,phase_conj,←frozen_fixedCircleField_eq,←star_pow,fixedCircleField_conj]

theorem frozen_field_bound_of_endpoints_and_circles
    (hCircle : ∀ p q : IntPoint, ConvexOn ℝ (Icc 0 1) (fun t =>
      fixedCircleField Stage1B.circles ((segment (pointComplex p) (pointComplex q) t)^2) -
        (fastCircleSecond Stage1B.circles p q : ℝ)/(unit:ℝ)*t^2/2))
    (hEndpoint : ∀ e∈Stage1B.Full.endpointRows,
      frozenField (pointComplex e.point) ≤ (e.upper:ℝ)/unit)
    (n : ℕ) (hn : 0<n) (q : ℝ) (hq : bendNodeY n 17≤q)
    (a : BendParam) (ha : a.2∈Icc (0:ℝ) 1) :
    phaseReal (normalizedX a) (normalizedY n q a) +
      (140/46)*potential ((normalizedPoint n q a)^2) ≤
      (Stage1B.scalarCap:ℝ)/unit-4*max (normalizedY n q a-7) 0 := by
  have hI : a.2∈uIcc (0:ℝ) 1 := by rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)]; exact ha
  have hCurvature (l r : EndpointRow) (lower : ℤ) (hl : l∈Stage1B.Full.endpointRows)
      (_ : r∈Stage1B.Full.endpointRows) (hh : checkSecond Stage1B.circles l.point r.point lower=true) :
      ConvexOn ℝ (Icc 0 1) (fun t => frozenField (segment (pointComplex l.point) (pointComplex r.point) t)
        +max 0 (-(lower:ℝ))/(unit:ℝ)*t^2/2) := by
    have hR := List.all_eq_true.mp fullCertificateChecked.indexedGeometry.endpointsChecked _ hl
    have hy : 0≤l.point.y := by
      simp only [checkEndpointRow,checkEndpointUpper,Bool.and_eq_true,decide_eq_true_eq] at hR
      exact hR.1.1
    simpa only [frozenField, frozen_fixedCircleField_eq] using
      checked_curvature_convex Stage1B.circles l.point r.point lower hy hh
        (hCircle l.point r.point)
  have hTail (y : ℝ) (hy : 7≤y) :
      frozenField (pointAt true (knotX 17) y)≤frozenField (pointAt true (knotX 17) 7)-4*(y-7) := by
    simpa only [frozenField,pointAt,contourSide,ite_true,one_mul,sampleZ] using
      frozen_vertical_field_le (knotX 17) y hy
  have H := contour_field_bound_of_panel_and_tail frozenField frozenField_conj
    hEndpoint hCurvature hTail n hn q hq a hI
  simpa only [frozenField,phase,normalizedPoint_re,normalizedPoint_abs_im n q hq a hI] using H

end OddZetaFour.G46.Analysis

