import OddZetaFour.G46.Analysis.PhaseModel
import OddZetaFour.G46.Certificate.Analytic.FastGeometry
import Batteries.Tactic.OpenPrivate

/-! Match the signed endpoint inventory and the real phase primitive. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open OddZetaSix.B40a.Cert (primReal)
open Certificate.Analytic
open private phaseEnds from OddZetaFour.G46.Certificate.Analytic.FastGeometry

private def phaseList (blocks : List Block) : List (ℚ × ℤ) :=
  blocks.flatMap (fun b => [(b.left,-b.weight),(b.right,b.weight)])

private theorem exact_phase_endpoints :
    phaseEnds.map (fun e => ((e.1:ℚ)/curveUnit,e.2)) = phaseList phaseBlocks := by
  decide +kernel

private theorem block_sum_endpoints (x y : ℝ) (blocks : List Block) :
    ((phaseList blocks).map (fun e : ℚ × ℤ => (e.2:ℝ)*primReal (x+e.1) y)).sum =
      (blocks.map (fun b : Block => (b.weight:ℝ) *
        (primReal (x+b.right) y-primReal (x+b.left) y))).sum := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    simp only [phaseList,List.flatMap_cons,List.map_cons,List.map_append,List.sum_append,
      List.sum_cons,List.map_nil,List.sum_nil,add_zero,Int.cast_neg]
    rw [show (bs.flatMap _).map _ = (phaseList bs).map _ by rfl,ih]
    ring

theorem phaseReal_endpoints (x y : ℝ) :
    phaseReal x y = -2*y*Real.pi +
      (phaseEnds.map (fun e : ℤ × ℤ => (e.2:ℝ) * primReal (x+(e.1:ℝ)/curveUnit) y)).sum := by
  unfold phaseReal
  rw [←block_sum_endpoints,←exact_phase_endpoints,List.map_map]
  apply congrArg (fun u : ℝ => -2*y*Real.pi+u)
  apply congrArg List.sum
  apply congrArg (fun f : ℤ × ℤ → ℝ => phaseEnds.map f)
  funext e
  simp only [Function.comp_apply,Rat.cast_div,Rat.cast_intCast]

end OddZetaFour.G46.Analysis
