import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! The shifted inverse-square and inverse-cube tail bounds used by the
20-term small-band certificate. -/

noncomputable section

open Finset

namespace OddZetaFour.G46.Arithmetic

private theorem inv_sq_step (t : ℝ) (ht : 0 < t) :
    1/(t+1)^2 ≤ 1/t - 1/(t+1) := by
  have hs : 0 < t+1 := by linarith
  rw [div_sub_div _ _ ht.ne' hs.ne', div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [ht]

private theorem inv_cube_step (t : ℝ) (ht : 0 < t) :
    1/(t+1)^3 ≤ 1/(2*t^2) - 1/(2*(t+1)^2) := by
  have hs : 0 < t+1 := by linarith
  have he : 1/(2*t^2) - 1/(2*(t+1)^2) = (2*t+1)/(2*t^2*(t+1)^2) := by
    field_simp [ht.ne', hs.ne']
    ring
  rw [he, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hprod := mul_le_mul_of_nonneg_right
    (show 2*t^2 ≤ (2*t+1)*(t+1) by nlinarith only [ht]) (sq_nonneg (t+1))
  nlinarith only [hprod]

private theorem sum_shift_le_of_telescope (f F : ℝ → ℝ) (x : ℝ) (hx : 0 < x)
    (hF : ∀ t > 0, f (t+1) ≤ F t - F (t+1)) (N : ℕ) :
    ∑ i ∈ range N, f (x + (i : ℝ) + 1) ≤ F x - F (x + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc]
    have h := hF (x+N) (by positivity)
    linarith only [ih, h]

private theorem tsum_shift_le_of_telescope (f F : ℝ → ℝ) (x : ℝ) (hx : 0 < x)
    (hf : ∀ t > 0, 0 ≤ f t) (hF0 : ∀ t > 0, 0 ≤ F t)
    (hF : ∀ t > 0, f (t+1) ≤ F t - F (t+1)) :
    Summable (fun i : ℕ => f (x + (i : ℝ) + 1)) ∧
      (∑' i : ℕ, f (x + (i : ℝ) + 1)) ≤ F x := by
  have hnonneg (i : ℕ) := hf (x+(i : ℝ)+1) (by positivity)
  have hsum (N : ℕ) := (sum_shift_le_of_telescope f F x hx hF N).trans
    (sub_le_self _ (hF0 (x+N) (by positivity)))
  exact ⟨summable_of_sum_range_le hnonneg hsum, Real.tsum_le_of_sum_range_le hnonneg hsum⟩

private theorem twenty_add_series_le (f : ℝ → ℝ) (x C : ℝ)
    (h : Summable (fun i : ℕ => f (x + 19 + (i : ℝ) + 1)) ∧
      (∑' i : ℕ, f (x + 19 + (i : ℝ) + 1)) ≤ C) :
    (∑' i : ℕ, f (x + i)) ≤ (∑ i ∈ range 20, f (x + i)) + C := by
  have he (i : ℕ) : x + ((i+20 : ℕ) : ℝ) = x + 19 + (i : ℝ) + 1 := by
    push_cast
    ring
  have hs : Summable (fun i : ℕ => f (x + i)) := by
    apply (summable_nat_add_iff 20).mp
    simpa only [he] using h.1
  rw [← hs.sum_add_tsum_nat_add 20]
  simp_rw [he]
  exact add_le_add le_rfl h.2

theorem hurwitz_sq_twenty_le (x : ℝ) (hx : 0 < x) :
    (∑' i : ℕ, 1/(x+i)^2) ≤ (∑ i ∈ range 20, 1/(x+i)^2) + 1/(x+19) := by
  apply twenty_add_series_le (fun t => 1/t^2) x
  exact tsum_shift_le_of_telescope (fun t => 1/t^2) (fun t => 1/t) (x+19)
    (by positivity) (fun _ _ => by positivity) (fun _ _ => by positivity) inv_sq_step

theorem hurwitz_cube_twenty_le (x : ℝ) (hx : 0 < x) :
    (∑' i : ℕ, 1/(x+i)^3) ≤ (∑ i ∈ range 20, 1/(x+i)^3) + 1/(2*(x+19)^2) := by
  apply twenty_add_series_le (fun t => 1/t^3) x
  exact tsum_shift_le_of_telescope (fun t => 1/t^3) (fun t => 1/(2*t^2)) (x+19)
    (by positivity) (fun _ _ => by positivity) (fun _ _ => by positivity) inv_cube_step

end OddZetaFour.G46.Arithmetic

