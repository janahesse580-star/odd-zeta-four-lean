import OddZetaFour.G46.Analysis.LogSound
import OddZetaFour.G46.Analysis.PhaseConstants
import OddZetaFour.G46.Certificate.Analytic

/-! Semantics of the frozen basis, block-width, and energy constant. -/

noncomputable section
namespace OddZetaFour.G46.Analysis

open Certificate.Analytic

private theorem block_widths_positive :
    phaseBlocks.all (fun b => decide (0 < (Bounds.ofRat (b.right-b.left)).lo)) = true := by
  decide +kernel

private theorem block_factorial_encloses {b : Block} (hb : b ∈ phaseBlocks) :
    Encloses
      (-((Bounds.ofRat (b.right-b.left))*
        (((Bounds.ofRat (b.right-b.left)).ln Bounds.lnTwo)-Bounds.ofInt 1)).scale b.weight)
      (blockFactorialTerm b) := by
  have hpos := of_decide_eq_true (List.all_eq_true.mp block_widths_positive _ hb)
  have hw := encloses_ofRat (b.right-b.left)
  have hl := (hw.ln hpos lnTwo_encloses).sub (encloses_ofInt 1)
  have hh := ((hw.mul hl).scale b.weight).neg
  simpa [blockFactorialTerm,blockWidth,mul_comm (b.weight:ℝ)] using hh

theorem width_fold_encloses {bs : List Block} {b₀ : Bounds} {a₀ : ℝ}
    (hs : ∀ b ∈ bs, b ∈ phaseBlocks) (ha : Encloses b₀ a₀) :
    Encloses (bs.foldl (fun s b =>
      let l := Bounds.ofRat (b.right-b.left)
      s - (l*((l.ln Bounds.lnTwo)-Bounds.ofInt 1)).scale b.weight) b₀)
      (a₀+(bs.map blockFactorialTerm).sum) := by
  induction bs generalizing b₀ a₀ with
  | nil => simpa using ha
  | cons b bs ih =>
    rw [List.foldl_cons,List.map_cons,List.sum_cons,←add_assoc]
    exact ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))
      (ha.add (block_factorial_encloses (hs b (List.mem_cons_self ..))))

theorem constantUpper_sound (lowerEnergy : ℤ) :
    (70/46:ℝ)*(3-2*Real.log (2*(70/46:ℝ))) -
        (70/46:ℝ)*((lowerEnergy:ℝ)/unit) + blockFactorialConstant ≤
      (constantUpper lowerEnergy:ℝ)/unit := by
  have hr : Encloses rho (70/46:ℝ) := by
    simpa [rho] using encloses_ofRatio 70 46 (by decide)
  have hr₂ : Encloses twiceRho (2*(70/46:ℝ)) := by
    convert encloses_ofRatio 140 46 (by decide) using 1 <;> norm_num [twiceRho]
  have hp : 0 < twiceRho.lo := by decide
  have hLog := (hr₂.ln hp lnTwo_encloses).scale 2
  have hc := (hr.mul ((encloses_ofInt 3).sub hLog)).sub
    (hr.mul (encloses_point lowerEnergy))
  have hw := width_fold_encloses (bs := phaseBlocks) (fun _ h => h) hc
  apply (le_div_iff₀ unit_pos).2
  rw [mul_comm]
  simpa only [blockFactorialConstant,constantUpper,Int.cast_ofNat,mul_comm (2:ℝ)] using hw.2

theorem checked_constant_sound {lowerEnergy upper : ℤ} {e : ℝ}
    (h : checkConstant lowerEnergy upper = true) (he : (lowerEnergy:ℝ)/unit ≤ e) :
    (70/46:ℝ)*(3-2*Real.log (2*(70/46:ℝ))) -
        (70/46:ℝ)*e + blockFactorialConstant ≤ (upper:ℝ)/unit := by
  have hi : constantUpper lowerEnergy ≤ upper := of_decide_eq_true h
  have hiR : (constantUpper lowerEnergy:ℝ) ≤ (upper:ℝ) := by exact_mod_cast hi
  have hr : (70/46:ℝ)*((lowerEnergy:ℝ)/unit) ≤ (70/46:ℝ)*e :=
    mul_le_mul_of_nonneg_left he (by positivity)
  calc
    _ ≤ (70/46:ℝ)*(3-2*Real.log (2*(70/46:ℝ))) -
        (70/46:ℝ)*((lowerEnergy:ℝ)/unit) + blockFactorialConstant := by linarith only [hr]
    _ ≤ _ := constantUpper_sound lowerEnergy
    _ ≤ _ := div_le_div_of_nonneg_right hiR unit_pos.le

end OddZetaFour.G46.Analysis
