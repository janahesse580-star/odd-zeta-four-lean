import OddZetaFour.G46.Analysis.LogLowerSeries

/-! The frozen Jensen checker uses the left endpoint of a 16-entry log table. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open private logRatioLower from OddZetaFour.G46.Certificate.Analytic.FastLog

private theorem anchorLower_sound (i : ℕ) (hi : i < 16) :
    (logAnchorLowers[i]! : ℝ) ≤ unit*Real.log ((16+(i:ℝ))/16) := by
  have hc := fastLogConstantsChecked
  unfold checkFastLogConstants at hc
  have hlen : logAnchorLowers.length = 16 := by decide
  have hmem : (i,logAnchorLowers[i]!) ∈ (List.range 16).zip logAnchorLowers := by
    have h₁ : i < (List.range 16).length := by simpa using hi
    have h₂ : i < logAnchorLowers.length := by rwa [hlen]
    have hz : i < ((List.range 16).zip logAnchorLowers).length := by
      simpa [List.length_zip,hlen] using hi
    have h := List.getElem_mem (l := (List.range 16).zip logAnchorLowers) hz
    rw [getElem!_pos logAnchorLowers i h₂]
    simpa only [List.getElem_zip,List.getElem_range] using h
  have hr := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 _ hmem
  have hr' : logAnchorLowers[i]! ≤
      (Bounds.logPoint Bounds.lnTwo ((16+(i:ℤ))*unit/16)).lo := of_decide_eq_true hr
  have hu : unit = 16*6250000000000000000 := by decide
  have harg : (16+(i:ℤ))*unit/16 = (16+(i:ℤ))*6250000000000000000 := by
    rw [hu]
    rw [mul_comm (16:ℤ), ←mul_assoc,Int.mul_ediv_cancel _ (by decide : (16:ℤ) ≠ 0)]
  have hp : 0 < (16+(i:ℤ))*unit/16 := by rw [harg]; positivity
  have he : (↑((16+(i:ℤ))*unit/16):ℝ)/unit = (16+(i:ℝ))/16 := by
    rw [harg,hu]
    push_cast
    ring
  have hl := (logPoint_encloses lnTwo_encloses hp).1
  rw [he] at hl
  exact (by exact_mod_cast hr' : (logAnchorLowers[i]! : ℝ) ≤ _).trans hl

private theorem fastLnTwo_encloses : Encloses fastLnTwo (Real.log 2) := by
  have h : fastLnTwo.lo ≤ Bounds.lnTwo.lo ∧ Bounds.lnTwo.hi ≤ fastLnTwo.hi := by
    have hc := fastLogConstantsChecked
    unfold checkFastLogConstants at hc
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  have hl : (fastLnTwo.lo:ℝ) ≤ (Bounds.lnTwo.lo:ℝ) := by exact_mod_cast h.1
  have hu : (Bounds.lnTwo.hi:ℝ) ≤ (fastLnTwo.hi:ℝ) := by exact_mod_cast h.2
  exact ⟨hl.trans lnTwo_encloses.1,lnTwo_encloses.2.trans hu⟩

theorem fastLogLo_sound {x : ℤ} (hx : 0 < x) :
    (fastLogLo x : ℝ) ≤ unit*Real.log ((x:ℝ)/unit) := by
  let r := reduceLog x
  obtain ⟨hd,hn,hu,he⟩ := reduceLog_sound x hx
  let i : ℤ := 16*(r.num-r.den)/r.den
  let base := (16+i)*r.den
  have hin : 0 ≤ i := Int.ediv_nonneg (by linarith only [hn]) hd.le
  have hi : i < 16 := Int.ediv_lt_of_lt_mul hd (by linarith only [hu])
  have hi' : i.toNat < 16 := by omega
  have hdR : (0:ℝ) < r.den := by exact_mod_cast hd
  have hnR : (0:ℝ) < r.num := by exact_mod_cast hd.trans_le hn
  have hbase : 0 < base := mul_pos (by linarith only [hin]) hd
  have hbaseR : (0:ℝ) < base := by exact_mod_cast hbase
  have hI : (↑i.toNat:ℝ) = (i:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hin
  have hbnum : base ≤ 16*r.num := by
    have h := Int.ediv_mul_le (16*(r.num-r.den)) hd.ne'
    unfold base
    linarith only [h]
  let bin := r.e * (if r.e < 0 then fastLnTwo.hi else fastLnTwo.lo)
  have hbin : (bin:ℝ) ≤ unit*((r.e:ℝ)*Real.log 2) := by
    have h := (fastLnTwo_encloses.scale r.e).1
    by_cases hh : r.e < 0 <;>
      simpa [bin,Bounds.scale,hh,mul_comm (r.e:ℝ)] using h
  have harg : (x:ℝ)/unit = (2:ℝ)^r.e*((16+(i.toNat:ℝ))/16)*((16*(r.num:ℝ))/(base:ℝ)) := by
    rw [he,hI]
    have hiR : 0 < 16+(i:ℝ) := by
      have h : (0:ℝ) ≤ i := by exact_mod_cast hin
      linarith
    unfold base
    push_cast
    field_simp [hdR.ne',hiR.ne'] <;> ring
  have hlog : Real.log ((x:ℝ)/unit) =
      (r.e:ℝ)*Real.log 2 + Real.log ((16+(i.toNat:ℝ))/16) +
        Real.log ((↑(16*r.num):ℝ)/(base:ℝ)) := by
    rw [harg, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_zpow]
    push_cast
    ring
  have hcode : fastLogLo x =
      bin + logAnchorLowers[i.toNat]! + logRatioLower (16*r.num) base := by
    let e := if belowDyadic x (initialLogExponent x) then initialLogExponent x-1
      else initialLogExponent x
    have hr : r = if e < 0 then ⟨e,x*(2:ℤ)^e.natAbs,unit⟩
      else ⟨e,x,unit*(2:ℤ)^e.natAbs⟩ := rfl
    have hguard : r.den ≤ r.num ∧ r.num < 2*r.den := ⟨hn,hu⟩
    change (match (if e < 0 then (x*(2:ℤ)^e.natAbs,unit)
        else (x,unit*(2:ℤ)^e.natAbs)) with
      | (n,d) => if d ≤ n ∧ n < 2*d then
          let k := 16*(n-d)/d
          e * (if e < 0 then fastLnTwo.hi else fastLnTwo.lo) +
            logAnchorLowers[k.toNat]! + logRatioLower (16*n) ((16+k)*d)
        else (Bounds.logPoint Bounds.lnTwo x).lo) = _
    dsimp only [bin,i,base]
    rw [hr] at hguard ⊢
    by_cases h : e < 0 <;> simp only [h,ite_true,ite_false] at hguard ⊢ <;> simp [hguard]
  have ha := anchorLower_sound i.toNat hi'
  have hrem := logRatioLower_sound hbase hbnum
  rw [hcode,hlog]
  push_cast at hrem ⊢
  linarith only [hbin,ha,hrem]

end OddZetaFour.G46.Analysis
