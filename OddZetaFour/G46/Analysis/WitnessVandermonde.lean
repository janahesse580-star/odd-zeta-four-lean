import OddZetaFour.G46.Analysis.WitnessGeometry
import OddZetaSix.B40a.Analysis.VandermondeEnergy

/-! The actual witness controls the square of the Vandermonde, including
coincident points and the regularizing diagonal. -/

noncomputable section
namespace OddZetaFour.G46.Analysis

open Finset Filter Real
open scoped Topology
open OddZetaSix.B40a (circlePotential interaction_comm continuous_circlePotential
  circleInteraction_ge_log vandermonde_witness_bound)
open OddZetaSix.B40a.Orbit (interaction)

theorem interaction_ge_log_radius_right (u v : ℂ) {r s : ℝ} (hs : 0 < s) :
    Real.log s ≤ interaction u v r s := by
  unfold interaction
  rw [←circleAverage_const (Real.log s) u r]
  apply circleAverage_mono continuousOn_const.circleIntegrable'
    (continuous_circlePotential v s hs).continuousOn.circleIntegrable'
  intro z _
  unfold circlePotential
  exact Real.log_le_log hs (le_max_left _ _)

theorem interaction_ge_log_clipped_square (u v : ℂ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Real.log (max (max (‖u-v‖^2) (r^2)) (s^2)) ≤ 2*interaction u v r s := by
  have hr' := interaction_ge_log_radius_right v u (r := s) hr
  rw [interaction_comm _ _ hs hr] at hr'
  have hs' := interaction_ge_log_radius_right u v (r := r) hs
  rcases le_total (‖u-v‖^2) (r^2) with h|h
  · rw [max_eq_right h]
    rcases le_total (r^2) (s^2) with hl|hl
    · rw [max_eq_right hl,Real.log_pow]
      simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_left hs' (by norm_num : (0:ℝ) ≤ 2)
    · rw [max_eq_left hl,Real.log_pow]
      simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 2)
  · rw [max_eq_left h]
    rcases le_total (‖u-v‖^2) (s^2) with hl|hl
    · rw [max_eq_right hl,Real.log_pow]
      simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_left hs' (by norm_num : (0:ℝ) ≤ 2)
    · have hne : u ≠ v := by
        intro he
        rw [he,sub_self,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
        exact (not_le_of_gt (sq_pos_of_pos hr)) h
      have hh := circleInteraction_ge_log v u s r hs hr hne
      change Real.log ‖u-v‖ ≤ interaction u v r s at hh
      rw [max_eq_left hl,Real.log_pow]
      simpa only [Nat.cast_ofNat] using mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)

set_option maxRecDepth 2048 in
theorem witness_vandermonde {h : ℕ} (z : Fin h → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ‖(Matrix.vandermonde z).det^2‖ ≤ Real.exp
      (2*(h:ℝ)*(∑ i, potential (z i)) + 2*(h:ℝ)^2*ε*energyErrorSlope -
        (h:ℝ)^2*energy-(h:ℝ)*Real.log ε) := by
  have hm : (∑ k : CircleIndex,(h:ℝ)*circleMass k)=h := by rw [←mul_sum,circleMass_sum,mul_one]
  have H := vandermonde_witness_bound z circleCenter circleRadius (fun k => (h:ℝ)*circleMass k)
    circleRadius_pos (fun k => mul_nonneg (by positivity) (circleMass_pos k).le) hm hε
  apply H.trans_eq
  congr 1
  have cross (i : Fin h) :
      (∑ k : CircleIndex,(h:ℝ)*circleMass k*
        (circlePotential (circleCenter k) (circleRadius k) (z i)+ε/circleRadius k)) =
      (h:ℝ)*potential (z i)+(h:ℝ)*ε*energyErrorSlope := by
    unfold potential energyErrorSlope
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  have eng :
      (∑ k : CircleIndex,∑ l : CircleIndex,(h:ℝ)*circleMass k*((h:ℝ)*circleMass l)*
        interaction (circleCenter k) (circleCenter l) (circleRadius k) (circleRadius l)) =
      (h:ℝ)^2*energy := by
    unfold energy
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    ring
  simp_rw [cross,eng,sum_add_distrib,←mul_sum]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end OddZetaFour.G46.Analysis
