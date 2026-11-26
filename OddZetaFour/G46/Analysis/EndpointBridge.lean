import OddZetaFour.G46.Analysis.PhaseEndpointSound
import OddZetaFour.G46.Analysis.PotentialEndpointSound
import OddZetaFour.G46.Analysis.FrozenCircleBinding
import OddZetaFour.G46.Analysis.FastTransLogSound

/-! The endpoint upper bound for the exact phase plus potential. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic

theorem frozen_endpoint_upper (e : EndpointRow) (he : e ∈ Stage1B.Full.endpointRows) :
    phase (pointComplex e.point)+(140/46:ℝ)*potential ((pointComplex e.point)^2) ≤
      (e.upper:ℝ)/unit := by
  have data := Stage1B.fullCertificateChecked.indexedGeometry
  have hc := List.all_eq_true.mp data.endpointsChecked e he
  change checkEndpointUpper Stage1B.trans Stage1B.circles e.point e.upper = true at hc
  have hphase := checked_phase_endpoint (fun ha hl => ha.fastLog data.table hl) data.table hc
  have hcircle := fastCircleEndpoint_sound (fastTrans_logUpperPoint_sound data.table)
    Stage1B.circles e.point frozen_fixed_circles_valid
  have H : fastEndpoint Stage1B.trans Stage1B.circles e.point ≤ e.upper :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2
  have HR : (fastEndpoint Stage1B.trans Stage1B.circles e.point:ℝ) ≤ e.upper := by
    exact_mod_cast H
  rw [←frozen_fixedCircleField_eq]
  apply (add_le_add hphase hcircle).trans
  change _ ≤ (e.upper:ℝ)/unit
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ unit_pos.le
  simpa only [fastEndpoint,Int.cast_add] using HR

end OddZetaFour.G46.Analysis
