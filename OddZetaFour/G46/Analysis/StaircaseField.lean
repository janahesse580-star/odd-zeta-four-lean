import OddZetaFour.G46.Model
import OddZetaFour.G46.Analysis.PhaseModel
import OddZetaFour.G46.Analysis.PhaseConstants
import OddZetaSix.B40a.Analysis.FiniteBlockRate

/-! Identification of the staircase factor fields with the frozen signed blocks. -/
noncomputable section

namespace OddZetaFour.G46.Analysis

open OddZetaSix OddZetaSix.B40a.Cert Finset
open Certificate.Analytic (Block)

def leftStart (b : Fin 5) : ℝ := ((zeroStart b : ℝ)-41)/46
def rightStart (b : Fin 5) : ℝ := (41-(zeroEnd b : ℝ))/46
def zeroFraction (b : Fin 5) : ℝ := (zeroLength b : ℝ)/46
def poleStart (b : Fin 10) : ℝ := ((offsets b : ℝ)-23)/46
def poleLength (b : Fin 10) : ℕ := 46-2*offsets b
def poleFraction (b : Fin 10) : ℝ := (poleLength b : ℝ)/46

private def blockAt (x y : ℝ) (b : Block) : ℝ :=
  (b.weight : ℝ)*blockField (x+b.left) y (blockWidth b)

private theorem blockAt_eq (x y : ℝ) (b : Block) :
    blockAt x y b =
      (b.weight : ℝ)*(primReal (x+b.right) y-primReal (x+b.left) y) + blockFactorialTerm b := by
  unfold blockAt blockField blockFactorialTerm
  rw [show x+(b.left : ℝ)+blockWidth b=x+(b.right : ℝ) by unfold blockWidth; push_cast; ring]
  ring

private theorem field_sum_decompose (x y : ℝ) :
    (Certificate.Analytic.phaseBlocks.map (blockAt x y)).sum =
      (∑ b : Fin 5, (blockField (x+leftStart b) y (zeroFraction b) +
        blockField (x+rightStart b) y (zeroFraction b))) -
      ∑ b : Fin 10, blockField (x+poleStart b) y (poleFraction b) := by
  simp only [Certificate.Analytic.phaseBlocks,List.flatMap_cons,List.flatMap_nil,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.cons_append,List.nil_append,
    Fin.sum_univ_succ,Fin.sum_univ_zero,
    blockAt,blockWidth,leftStart,rightStart,poleStart,zeroFraction,poleFraction,poleLength,
    zeroStart,zeroEnd,zeroLength,offsets,Matrix.cons_val_zero,Matrix.cons_val_succ]
  norm_num [Int.toNat]
  ring_nf

theorem staircase_phase_decompose (x y : ℝ) :
    phaseReal x y + 2*y*Real.pi + blockFactorialConstant =
      (∑ b : Fin 5, (blockField (x+leftStart b) y (zeroFraction b) +
        blockField (x+rightStart b) y (zeroFraction b))) -
      ∑ b : Fin 10, blockField (x+poleStart b) y (poleFraction b) := by
  rw [←field_sum_decompose]
  unfold phaseReal blockFactorialConstant
  rw [show blockAt x y = (fun b : Block =>
      (b.weight : ℝ)*(primReal (x+b.right) y-primReal (x+b.left) y) + blockFactorialTerm b) from
    funext (blockAt_eq x y), List.sum_map_add]
  ring

end OddZetaFour.G46.Analysis
