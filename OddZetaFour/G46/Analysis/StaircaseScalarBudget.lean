import OddZetaFour.G46.Analysis.StaircaseBlockBounds

/-! A uniform polynomial prefactor and the block error are absorbed in any strict rate margin. -/
noncomputable section

namespace OddZetaFour.G46.Analysis

open Filter
open scoped Topology

theorem absorb_staircase_scalar_budget (p κ c δ : ℝ) (k : ℕ)
    (hκ : 0<κ) (hδ : 0<δ) :
    ∃ η : ℝ, 0<η ∧ ∀ᶠ n : ℕ in atTop,
      κ*(staircaseScale n)^k*
          Real.exp (staircaseScale n*p+staircaseBlockError (staircaseScale n) η+c) ≤
        Real.exp (staircaseScale n*(p+δ)) := by
  let η := δ/(20*Real.pi)
  have hη : 0<η := div_pos hδ (mul_pos (by norm_num) Real.pi_pos)
  refine ⟨η,hη,?_⟩
  let A := Real.log κ+40/η+6010+c
  have L := (const_log_over_staircaseScale A ((k:ℝ)+10)).eventually_lt_const
    (show 0<δ/2 by positivity)
  filter_upwards [L,eventually_gt_atTop (0:ℕ)] with n hnL hn
  have D : 0<staircaseScale n := by unfold staircaseScale; positivity
  have hκD : 0<κ*(staircaseScale n)^k := mul_pos hκ (pow_pos D _)
  rw [←Real.log_le_iff_le_exp (mul_pos hκD (Real.exp_pos _)),
    Real.log_mul hκD.ne' (Real.exp_ne_zero _),Real.log_exp,
    Real.log_mul hκ.ne' (pow_ne_zero _ D.ne'),Real.log_pow]
  have B := (div_lt_iff₀ D).mp hnL
  have H : 10*Real.pi*η=δ/2 := by dsimp [η]; field_simp [Real.pi_ne_zero] <;> ring
  unfold A at B
  unfold staircaseBlockError
  nlinarith only [B,congrArg (fun x : ℝ=>staircaseScale n*x) H]

end OddZetaFour.G46.Analysis

