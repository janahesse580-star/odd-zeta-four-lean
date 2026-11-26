import OddZetaFour.G46.Analysis.FrozenFieldCore
import OddZetaFour.G46.Analysis.CirclePanel

/-! The certified finite panel and tail estimate for the full witness. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Set Certificate.Analytic

theorem frozen_field_bound_of_endpoints
    (hEndpoint : ∀ e∈Stage1B.Full.endpointRows,
      frozenField (pointComplex e.point) ≤ (e.upper:ℝ)/unit)
    (n : ℕ) (hn : 0<n) (q : ℝ) (hq : bendNodeY n 17≤q)
    (a : BendParam) (ha : a.2∈Icc (0:ℝ) 1) :
    phaseReal (normalizedX a) (normalizedY n q a) +
      (140/46)*potential ((normalizedPoint n q a)^2) ≤
      (Stage1B.scalarCap:ℝ)/unit-4*max (normalizedY n q a-7) 0 :=
  frozen_field_bound_of_endpoints_and_circles
    (fun p q => fastCircleSecond_convex p q Stage1B.circles frozen_fixed_circles_valid)
    hEndpoint n hn q hq a ha

end OddZetaFour.G46.Analysis
