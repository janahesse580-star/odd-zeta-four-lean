import OddZetaFour.G46.Arithmetic.SmallSlotEnvelopeBound
import OddZetaFour.G46.Arithmetic.SmallPeriodGrid

/-! Discretization error for the actual small-prime folded estimate. -/

noncomputable section

open Finset

namespace OddZetaFour.G46.Arithmetic
/-- Absorb the center and all radius walls into a uniform one-prime
error while retaining the true signed determinant on the left. -/
theorem smallActual_le_integral_with_walls (n p : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    (hsq : 140*n < p^2) :
    let q := 140*n/p
    signedPrimeExponent n p ≤
      (p : ℝ)/2 * (∫ u in (0 : ℝ)..1, (smallSlotEnvelope q
        (smallPeriodicScore ((n : ℝ)/p) u).toNat : ℝ)) +
      31*(smallWallSlotError q : ℝ) +
      10*((23*n/p+1 : ℕ) : ℝ)*(24+2*(q : ℝ)) := by
  let q := 140*n/p
  have hp : 0 < p := by omega
  let W := radiusWallSet n p hp
  let B (r : ℕ) := (smallPeriodicScore ((n : ℝ)/p) ((r : ℝ)/p)).toNat
  let f (r : Fin (p/2+1)) : ℝ := (smallSlotEnvelope q (B r.val) : ℝ)
  let F (z : ℤ) : ℝ := smallSlotEnvelope q z.toNat
  let C : ℝ := 10*((23*n/p+1 : ℕ) : ℝ)*(24+2*(q : ℝ))
  let M : ℝ := smallWallSlotError q
  have hbase := smallActual_finiteEnvelope n p hp2 hsq
  change signedPrimeExponent n p ≤ _ at hbase
  have hrows :
      (∑ r : Fin (p/2+1), if r.val = 0 then
        (fiberDegree n p hp r : ℝ)*((smallActualScore n p r.val : ℝ)+2*q)
      else (smallSlotEnvelope q (smallActualScore n p r.val) : ℝ)) ≤
        ∑ r, ((if r.val = 0 then C else f r) + (if r ∈ W then M else 0)) := by
    apply sum_le_sum
    intro r _
    have hB := smallActualScore_le n p hp2 (by omega) r.val
    have hM : 0 ≤ M := Nat.cast_nonneg (smallWallSlotError q)
    have hW : 0 ≤ (if r ∈ W then M else 0) := by
      split
      · exact hM
      · exact le_rfl
    by_cases h0 : r.val = 0
    · rw [if_pos h0, if_pos h0]
      apply (le_add_of_le_of_nonneg ?_ hW)
      have hCenter : fiberDegree n p hp r*(smallActualScore n p r.val+2*q) ≤
          10*(23*n/p+1)*(24+2*q) :=
        Nat.mul_le_mul (small_centerDegree_le n p hp r h0) (Nat.add_le_add_right hB (2*q))
      change (fiberDegree n p hp r : ℝ)*((smallActualScore n p r.val : ℝ)+2*q) ≤
        10*((23*n/p+1 : ℕ) : ℝ)*(24+2*(q : ℝ))
      exact_mod_cast hCenter
    · rw [if_neg h0, if_neg h0]
      by_cases hWall : r ∈ W
      · rw [if_pos hWall]
        have hcost : (smallSlotEnvelope q (smallActualScore n p r.val) : ℝ) ≤ M := by
          change (smallSlotEnvelope q (smallActualScore n p r.val) : ℝ) ≤
            (smallWallSlotError q : ℝ)
          exact_mod_cast smallSlotEnvelope_le_wall q _ hB
        have hf : 0 ≤ f r := Nat.cast_nonneg (smallSlotEnvelope q (B r.val))
        exact hcost.trans (by linarith only [hf])
      · rw [if_neg hWall, add_zero, smallActualScore_eq_periodic n p hp2 (by omega) r hWall]
  have hWallSum : (∑ r : Fin (p/2+1), if r ∈ W then M else 0) ≤ 31*M := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, univ_inter]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast radiusWallSet_card n p hp
  have hGrid := small_positive_grid_le_integral n p hp F (fun z => Nat.cast_nonneg _)
  have hPosSum :
      (∑ r : Fin (p/2+1), if r.val=0 then C else f r) =
        C + ∑ j ∈ range (p/2), F (smallPeriodicScore ((n : ℝ)/p) (((j : ℝ)+1)/p)) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.succ_ne_zero, ite_true, ite_false]
    have he (j : Fin (p/2)) : f j.succ =
        F (smallPeriodicScore ((n : ℝ)/p) (((j.val : ℝ)+1)/p)) := by
      simp only [f,B,F,Fin.val_succ,Nat.cast_succ]
    simp_rw [he]
    exact congrArg (C+·) (Fin.sum_univ_eq_sum_range
      (fun j : ℕ => F (smallPeriodicScore ((n : ℝ)/p) (((j : ℝ)+1)/p))) _)
  have hmain := hbase.trans hrows
  rw [sum_add_distrib,hPosSum] at hmain
  exact hmain.trans (show _ ≤ _ from by linarith only [hGrid,hWallSum])

end OddZetaFour.G46.Arithmetic

