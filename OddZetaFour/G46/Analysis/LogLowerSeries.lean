import OddZetaFour.G46.Analysis.LogSound
import OddZetaFour.G46.Certificate.Analytic.FastLog

/-! Soundness of the floor-rounded atanh terms in the frozen Jensen checker. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic Finset
open private logRatioLower from OddZetaFour.G46.Certificate.Analytic.FastLog

private theorem lowerLogFold (z₂ : ℤ) (x : ℝ) (hx : 0 ≤ x)
    (hz₂ : 0 ≤ z₂) (hz : (z₂:ℝ) ≤ unit*x^2)
    (j m : ℕ) (t s : ℤ) (ht : 0 ≤ t) (ht' : (t:ℝ) ≤ unit*x^(2*j+1)) :
    ((((List.range' j m).foldl (fun (u,v) k =>
      (u*z₂/unit, v+2*u/(2*(k:ℤ)+1))) (t,s)).2:ℤ):ℝ) ≤
      s+unit*((List.range' j m).map
        (fun k : ℕ => 2*x^(2*k+1)/(2*(k:ℝ)+1))).sum := by
  induction m generalizing j t s with
  | zero => simp
  | succ m ih =>
    rw [List.range'_succ,List.foldl_cons,List.map_cons,List.sum_cons]
    have hnew : 0 ≤ t*z₂/unit := Int.ediv_nonneg (mul_nonneg ht hz₂) unit_pos_int.le
    have hnew' : ((t*z₂/unit:ℤ):ℝ) ≤ unit*x^(2*(j+1)+1) := by
      apply (int_floor_le_div _ _ unit_pos_int).trans
      push_cast
      have hzr : (0:ℝ) ≤ z₂ := by exact_mod_cast hz₂
      have H := mul_le_mul ht' hz hzr (mul_nonneg unit_pos.le (pow_nonneg hx _))
      have hex : 2*(j+1)+1 = (2*j+1)+2 := by omega
      rw [hex,pow_add]
      apply (div_le_iff₀ unit_pos).2
      convert H using 1 <;> ring
    have hj : 0 < 2*(j:ℤ)+1 := by positivity
    have hterm : ((2*t/(2*(j:ℤ)+1):ℤ):ℝ) ≤ unit*(2*x^(2*j+1)/(2*(j:ℝ)+1)) := by
      apply (int_floor_le_div _ _ hj).trans
      push_cast
      rw [←mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [ht']
    apply (ih (j+1) _ _ hnew hnew').trans
    push_cast
    linarith only [hterm]

theorem logRatioLower_sound {n d : ℤ} (hd : 0 < d) (hn : d ≤ n) :
    (logRatioLower n d:ℝ) ≤ unit*Real.log ((n:ℝ)/d) := by
  have hdiff : 0 ≤ n-d := by omega
  have hsum : 0 < n+d := by omega
  let x : ℝ := (↑(n-d):ℝ)/↑(n+d)
  let z : ℤ := ((n-d)*unit)/(n+d)
  let z₂ : ℤ := z*z/unit
  have hx : 0 ≤ x := by
    exact div_nonneg (by exact_mod_cast hdiff) (by exact_mod_cast hsum.le)
  have hsR : (0:ℝ) < ↑(n+d) := by exact_mod_cast hsum
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hx1 : x < 1 := by
    unfold x
    rw [div_lt_one hsR]
    exact_mod_cast (show n-d < n+d by omega)
  have hz : 0 ≤ z := Int.ediv_nonneg (mul_nonneg hdiff unit_pos_int.le) hsum.le
  have hz' : (z:ℝ) ≤ unit*x := by
    apply (int_floor_le_div _ _ hsum).trans_eq
    push_cast
    dsimp [x]
    push_cast
    ring
  have hz₂ : 0 ≤ z₂ := Int.ediv_nonneg (mul_nonneg hz hz) unit_pos_int.le
  have hz₂' : (z₂:ℝ) ≤ unit*x^2 := by
    apply (int_floor_le_div _ _ unit_pos_int).trans
    push_cast
    apply (div_le_iff₀ unit_pos).2
    have H := pow_le_pow_left₀ (show 0 ≤ (z:ℝ) by exact_mod_cast hz) hz' 2
    convert H using 1 <;> ring
  have h := lowerLogFold z₂ x hx hz₂ hz₂' 0 5 z 0 hz (by simpa using hz')
  simp only [←List.range_eq_range',Int.cast_zero,zero_add] at h
  have hS : ((List.range 5).map (fun j : ℕ => 2*x^(2*j+1)/(2*(j:ℝ)+1))).sum =
      2*∑ j ∈ range 5, x^(2*j+1)/(2*(j:ℝ)+1) := by
    rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range,mul_sum]
    apply sum_congr rfl
    intro j _
    ring
  rw [hS] at h
  have he : (1+x)/(1-x) = (n:ℝ)/d := by
    apply (div_eq_iff (by linarith : 1-x ≠ 0)).2
    unfold x
    have hsR' : (n:ℝ)+d ≠ 0 := by exact_mod_cast hsum.ne'
    push_cast
    field_simp [hsR',hdR.ne'] <;> ring
  have hlo := Real.sum_range_le_log_div hx hx1 5
  rw [he] at hlo
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hlo]) unit_pos.le)

end OddZetaFour.G46.Analysis
