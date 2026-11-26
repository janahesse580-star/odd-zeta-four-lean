import OddZetaFour.G46.Analysis.DeterminantRateReduction
import OddZetaFour.G46.Analysis.EndpointBridge
import OddZetaFour.G46.Analysis.FrozenField
import OddZetaFour.G46.Analysis.ScalarContourRate
import OddZetaFour.G46.Analysis.WitnessBridge

/-! The determinant rate for the frozen G46 witness. -/

namespace OddZetaFour.G46.Analysis

open Filter Certificate.Analytic
open scoped Topology

theorem eventually_abs_det_le :
    ∀ᶠ n : ℕ in atTop,
      |(fourFunctional n).det| ≤ Real.exp ((-6110/1000:ℝ)*normalizer n) := by
  have hf : FieldCap ((Stage1B.scalarCap:ℝ)/unit) := by
    intro n q a hn hq ha
    exact frozen_field_bound_of_endpoints
      (fun e he => frozen_endpoint_upper e he) n hn q hq a ha
  apply eventually_abs_det_le_of_contour_and_energy frozen_jensen_energy_lower
  intro δ hδ
  filter_upwards [scalar_contour_rate hf δ hδ] with n hn
  have hq := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (bendNodeY n 17))
  filter_upwards [hq] with q hq
  simpa only [staircaseScale] using hn (q:ℝ) hq

end OddZetaFour.G46.Analysis
