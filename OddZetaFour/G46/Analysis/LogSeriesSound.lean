import OddZetaFour.G46.Analysis.IntervalSound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Batteries.Tactic.OpenPrivate

/-! The frozen atanh recurrence and its absolute one-unit truncation error. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic Finset

open private atanhLog from OddZetaFour.G46.Certificate.Analytic.Bounds

private noncomputable def logTerm (x : ℝ) (j : ℕ) : ℝ :=
  (2*x^(2*j+1))/(2*(j : ℝ)+1)

private theorem log_fold (z : Bounds) (x : ℝ) (hz : Encloses z x)
    (m j : ℕ) (t s : Bounds) (v : ℝ)
    (ht : Encloses t (x^(2*j+1))) (hs : Encloses s v) :
    Encloses (((List.range' j m).foldl (fun (a,b) k =>
      (a*z.square,b+(a.scale 2).divInt (2*(k : ℤ)+1))) (t,s)).2)
      (v+((List.range' j m).map (logTerm x)).sum) := by
  induction m generalizing j t s v with
  | zero => simpa using hs
  | succ m ih =>
    rw [List.range'_succ, List.foldl_cons, List.map_cons, List.sum_cons, ←add_assoc]
    have ht' : Encloses (t*z.square) (x^(2*(j+1)+1)) := by
      have he : 2*(j+1)+1 = (2*j+1)+2 := by omega
      rw [he,pow_add]
      exact ht.mul hz.square
    have hden : 0 < 2*(j : ℤ)+1 := by positivity
    have hterm : Encloses ((t.scale 2).divInt (2*(j : ℤ)+1)) (logTerm x j) := by
      have h := (ht.scale 2).divInt hden
      unfold logTerm
      push_cast at h
      simpa only [mul_comm (2 : ℝ)] using h
    exact ih (j+1) _ _ _ ht' (hs.add hterm)

theorem atanh_series_encloses {z : Bounds} {x : ℝ} (hz : Encloses z x)
    (hx : 0 ≤ x) (h1 : x ≤ 1/3) :
    Encloses (atanhLog z) (Real.log ((1+x)/(1-x))) := by
  have hsmall : x < 1 := by linarith
  let S := ∑ j ∈ range 22, logTerm x j
  have hfold := log_fold z x hz 22 0 z (Bounds.point 0) 0
    (by simpa using hz) (by simp [Encloses, Bounds.point])
  rw [←List.range_eq_range',zero_add] at hfold
  have hS : ((List.range 22).map (logTerm x)).sum = S := by
    unfold S
    rw [←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  rw [hS] at hfold
  have hterm : S = 2*∑ i ∈ range 22, x^(2*i+1)/(2*(i : ℝ)+1) := by
    unfold S
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    unfold logTerm
    ring
  have hlo : S ≤ Real.log ((1+x)/(1-x)) := by
    rw [hterm]
    linarith only [Real.sum_range_le_log_div hx hsmall 22]
  have hR := (abs_le.mp (Real.sum_range_sub_log_div_le
    (show |x| < 1 by rwa [abs_of_nonneg hx]) 22)).2
  rw [abs_of_nonneg hx] at hR
  have hdiff : Real.log ((1+x)/(1-x))-S ≤ 2*x^45/(1-x^2) := by
    rw [hterm]
    norm_num at hR
    rw [mul_div_assoc]
    linarith only [hR]
  have hpow : x^45 ≤ (1/3:ℝ)^45 := pow_le_pow_left₀ hx h1 _
  have hx2 : x^2 ≤ (1/3:ℝ)^2 := pow_le_pow_left₀ hx h1 _
  have hd : 0 < 1-x^2 := by nlinarith
  have htail : 2*x^45/(1-x^2) ≤ 2*(1/3:ℝ)^45/(1-(1/3:ℝ)^2) := by
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hd.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith))
  have hup : (unit : ℝ)*(Real.log ((1+x)/(1-x))-S) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hdiff.trans htail) unit_pos.le).trans (by norm_num [unit])
  unfold atanhLog
  change Encloses
    ⟨(((List.range 22).foldl (fun (t,s) k =>
      (t*z.square,s+(t.scale 2).divInt (2*(k : ℤ)+1))) (z,Bounds.point 0)).2.lo),
      (((List.range 22).foldl (fun (t,s) k =>
      (t*z.square,s+(t.scale 2).divInt (2*(k : ℤ)+1))) (z,Bounds.point 0)).2.hi)+1⟩ _
  refine ⟨hfold.1.trans (mul_le_mul_of_nonneg_left hlo unit_pos.le),?_⟩
  push_cast
  linarith only [hfold.2,hup]

theorem lnTwo_encloses : Encloses Bounds.lnTwo (Real.log 2) := by
  have h := atanh_series_encloses (encloses_ofRatio 1 3 (by decide))
    (by norm_num) (by norm_num)
  have heq : ((1:ℝ)+(1:ℤ)/(3:ℤ))/(1-(1:ℤ)/(3:ℤ)) = 2 := by norm_num
  rw [heq] at h
  exact h

end OddZetaFour.G46.Analysis
