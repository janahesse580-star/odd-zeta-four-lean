import OddZetaFour.G46.Analysis.ContourScalarDensity
import OddZetaFour.G46.Analysis.StaircaseScalarBudget
import OddZetaFour.G46.Analysis.EdgeLength
import OddZetaFour.G46.Analysis.WeightedContour

/-! Uniform integration of the weighted one-variable contour majorant. -/
noncomputable section

namespace OddZetaFour.G46.Analysis

open OddZetaSix OddZetaSix.B40a Complex Set Finset Filter MeasureTheory
open scoped Topology

private theorem finite_scalar {peak : ℝ} (hcap : FieldCap peak)
    (n : ℕ) (hn : 0<n) (hlarge : driftCost+1≤4*staircaseScale n)
    (q : ℝ) (hq : bendNodeY n 17 ≤ q) (η : ℝ) (hη : 0<η) :
    oneIntegral n q ≤ (1944*trigDecayConstant)*(staircaseScale n)^2*
      Real.exp (staircaseScale n*(peak+blockFactorialConstant)+
        staircaseBlockError (staircaseScale n) η+8*driftCost+7) := by
  let D := staircaseScale n
  let U := 6*trigDecayConstant*D*Real.exp
    (D*(peak+blockFactorialConstant)+staircaseBlockError D η+8*driftCost+7)
  have hu : 0≤U := by
    dsimp [U,D,staircaseScale]
    have := trigDecayConstant_positive
    positivity
  have I := one_integrable n q hq
  unfold bendMeasure at I
  have rows := Measure.ae_count_iff.mp I.prod_right_ae
  have R (e : BendEdge) : ∫ t : ℝ in Ioc 0 1, oneWeight n q (e,t) ≤ U*(9*D) := by
    let f := fun t : ℝ => U*lengthWeight n q (e,t)
    have hc : Continuous f := by
      have hconst (u v : ℝ) : Continuous (fun t : ℝ =>
          U*(‖edgeDelta n q e‖*Real.exp (-((1-t)*u+t*v)))) := by
        fun_prop
      by_cases he : e.2.val < 17
      · simpa only [f,lengthWeight,normalizedY,dite_eq_left he] using
          hconst (knotY e.2) (knotY ⟨e.2.val+1,by omega⟩)
      · simpa only [f,lengthWeight,normalizedY,dite_eq_right he] using
          hconst (knotY 17) (q/(46*(n:ℝ)))
    apply le_trans (b:=∫ t in Ioc 0 1, f t)
    · apply setIntegral_mono_on (rows e) (hc.intervalIntegrable (μ:=volume) 0 1).1 measurableSet_Ioc
      intro t ht
      simpa only [oneWeight,bendScaledSquare,lengthWeight,f,U,D] using
        edge_density hcap n hn hlarge q hq (e,t) ⟨ht.1.le,ht.2⟩ hη
    · unfold f
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left (le_trans (length_row n hn q hq e) _) hu
      dsimp [D,staircaseScale]
      ring_nf <;> exact le_rfl
  unfold oneIntegral bendMeasure
  rw [integral_prod _ I,integral_count]
  apply (sum_le_sum (s:=univ) (fun e _=>R e)).trans_eq
  simp [U,D,Fintype.card_prod]
  ring

/-- After radial damping, the finite truncations share one exponential bound;
the constant is uniform in the truncation height. -/
theorem scalar_contour_rate {peak : ℝ} (hcap : FieldCap peak) (δ : ℝ) (hδ : 0<δ) :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℝ, bendNodeY n 17 ≤ q →
      oneIntegral n q ≤ Real.exp (staircaseScale n*(peak+blockFactorialConstant+δ)) := by
  have hk : 0<1944*trigDecayConstant := mul_pos (by norm_num) trigDecayConstant_positive
  obtain ⟨η,hη,hbudget⟩ := absorb_staircase_scalar_budget (peak+blockFactorialConstant)
    (1944*trigDecayConstant) (8*driftCost+7) δ 2 hk hδ
  have H := staircaseScale_tendsto.eventually (eventually_ge_atTop (driftCost+1))
  filter_upwards [eventually_gt_atTop (0:ℕ),hbudget,H] with n hn hB hbig
  intro q hq
  have hD : 0≤staircaseScale n := by unfold staircaseScale; positivity
  have hlarge : driftCost+1≤4*staircaseScale n := by linarith only [hbig,hD]
  exact (finite_scalar hcap n hn hlarge q hq η hη).trans (by simpa only [add_assoc] using hB)

end OddZetaFour.G46.Analysis
