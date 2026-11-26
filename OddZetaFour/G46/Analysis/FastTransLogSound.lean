import OddZetaFour.G46.Analysis.TransTableSound
import OddZetaFour.G46.Analysis.FastLogRemainders

/-! Exact logarithmic table reduction and certified outward-rounded endpoints. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open private logAnchor logRemainderLower logRemainderUpper unitBinaryExponent
  from OddZetaFour.G46.Certificate.Analytic.FastTrans

private theorem anchor_data {t : FastTrans} (ht : t.check = true) {x : ℤ} (hx : 0 < x) :
    let (a,n,d) := logAnchor t x
    0 < d ∧ 0 ≤ n ∧ 64*n < d ∧
      ∃ A : ℝ, Encloses a A ∧ Real.log ((x:ℝ)/unit) = A+Real.log (1+(n:ℝ)/d) := by
  let r := reduceLog x
  obtain ⟨hd,hn,hu,he⟩ := reduceLog_sound x hx
  let j : ℤ := 64*r.num/r.den-64
  have hj₀ : 0 ≤ j := by
    exact sub_nonneg.mpr ((Int.le_ediv_iff_mul_le hd).2 (by linarith only [hn]))
  have hj : j < 64 := by
    have h := Int.ediv_lt_of_lt_mul hd (show 64*r.num < 128*r.den by linarith only [hu])
    dsimp [j]
    linarith only [h]
  let k := j.toNat
  have hk : k < 64 := by dsimp [k]; omega
  have hkj : (k:ℤ) = j := Int.toNat_of_nonneg hj₀
  let den : ℤ := (64+j)*r.den
  let num : ℤ := 64*r.num-den
  have hden : 0 < den := mul_pos (by linarith only [hj₀]) hd
  have hn₀ : 0 ≤ num := by
    have h := Int.ediv_mul_le (64*r.num) hd.ne'
    have hD : den = (64*r.num/r.den)*r.den := by dsimp [den,j]; ring
    unfold num
    rw [hD]
    exact sub_nonneg.mpr h
  have hnd : 64*num < den := by
    have h := Int.lt_ediv_add_one_mul_self (64*r.num) hd
    have h' : num < r.den := by
      have hEq : (64*r.num/r.den+1)*r.den = den+r.den := by
        dsimp only [den,j]
        ring
      rw [hEq] at h
      dsimp [num]
      linarith only [h]
    have hD : 64*r.den ≤ den := by
      unfold den
      exact mul_le_mul_of_nonneg_right (by linarith only [hj₀]) hd.le
    linarith only [hD,h']
  have hcode : logAnchor t x = (t.lnTwo.scale r.e+t.logTable.lookup k,num,den) := by
    unfold logAnchor
    let e := if belowDyadic x (initialLogExponent x) then initialLogExponent x-1
      else initialLogExponent x
    have hr : r = if e < 0 then ⟨e,x*(2:ℤ)^e.natAbs,unit⟩
      else ⟨e,x,unit*(2:ℤ)^e.natAbs⟩ := rfl
    change (match (if e < 0 then (x*(2:ℤ)^e.natAbs,unit)
      else (x,unit*(2:ℤ)^e.natAbs)) with
      | (n,d) => (t.lnTwo.scale e+t.logTable.lookup (64*n/d-64).toNat,
        64*n-(64+((64*n/d-64).toNat:ℤ))*d,(64+((64*n/d-64).toNat:ℤ))*d)) = _
    dsimp only [num,den,k,j] at ⊢
    dsimp only [j] at hj₀
    rw [hr] at hj₀ ⊢
    by_cases h : e < 0 <;>
      simp only [h,ite_true,ite_false] at hj₀ ⊢ <;>
      rw [Int.toNat_of_nonneg hj₀]
  rw [hcode]
  refine ⟨hden,hn₀,hnd,Real.log 2*(r.e:ℝ)+Real.log ((64+(k:ℝ))/64),?_ ,?_⟩
  · exact ((fastTrans_encloses_lnTwo ht).scale r.e).add (fastTrans_logAnchor_sound ht hk)
  · have hdR : (0:ℝ) < r.den := by exact_mod_cast hd
    have hdenR : (0:ℝ) < den := by exact_mod_cast hden
    have hnR : (0:ℝ) ≤ num := by exact_mod_cast hn₀
    have hBase : (0:ℝ) < 64+(k:ℝ) := by positivity
    have hrel : (r.num:ℝ)/r.den = ((64+(k:ℝ))/64)*(1+(num:ℝ)/den) := by
      have hDen' : (den:ℝ) = (64+(k:ℝ))*(r.den:ℝ) := by
        unfold den
        rw [←hkj]
        push_cast
        ring
      have hnum' : (num:ℝ) = 64*(r.num:ℝ)-(den:ℝ) := by
        unfold num
        push_cast
        ring
      rw [hnum',hDen']
      field_simp [hdR.ne',hBase.ne'] <;> ring
    rw [he,hrel,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
      (by positivity),Real.log_zpow]
    ring

theorem fastTrans_logPoint_encloses {t : FastTrans} (ht : t.check = true) {x : ℤ}
    (hx : 0 < x) : Encloses (t.logPoint x) (Real.log ((x:ℝ)/unit)) := by
  by_cases he : x = unit
  · subst x
    simp [FastTrans.logPoint,Encloses,Bounds.point,unit_pos.ne']
  have H := anchor_data ht hx
  generalize heq : logAnchor t x = b at H
  rcases b with ⟨a,n,d⟩
  obtain ⟨hd,hn,hnd,A,ha,hlog⟩ := H
  let l := n*unit/d
  let u := ceilDiv (n*unit) d
  have hl : 0 ≤ l := Int.ediv_nonneg (mul_nonneg hn unit_pos_int.le) hd.le
  have hL := int_floor_le_div (n*unit) d hd
  have hU := int_div_le_ceil (n*unit) d hd
  have h₀ : (l:ℝ)/unit ≤ (n:ℝ)/d := by
    apply (div_le_iff₀ unit_pos).2
    push_cast at hL
    rw [mul_comm,←mul_div_assoc,mul_comm (unit:ℝ)]
    exact hL
  have h₁ : (n:ℝ)/d ≤ (u:ℝ)/unit := by
    apply (le_div_iff₀ unit_pos).2
    push_cast at hU
    rw [mul_comm,←mul_div_assoc,mul_comm (unit:ℝ)]
    exact hU
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have hN : (0:ℝ) ≤ n := by exact_mod_cast hn
  have hu₀ : 0 ≤ u := by
    have h := (div_nonneg hN hD.le).trans h₁
    have h' : (0:ℝ) ≤ u := by simpa using (le_div_iff₀ unit_pos).mp h
    exact_mod_cast h'
  have hu : u < unit := by
    have hp : unit ≤ 64*(unit-1) := by decide
    have h := mul_le_mul_of_nonneg_left hp hn
    have h' := mul_le_mul_of_nonneg_right hnd.le (show 0 ≤ unit-1 by decide)
    have hbound : n*unit ≤ (unit-1)*d := by nlinarith only [h,h']
    unfold u ceilDiv
    have H := (Int.le_ediv_iff_mul_le hd).2 (show -(unit-1)*d ≤ -(n*unit) by
      rw [neg_mul]; exact neg_le_neg hbound)
    omega
  have hl' : l < unit := by
    have h := ((div_lt_one unit_pos).2 (show (u:ℝ) < unit by exact_mod_cast hu))
    exact_mod_cast (div_lt_one unit_pos).1 (h₀.trans_lt (h₁.trans_lt h))
  have hLo := (logRemainderLower_sound l hl hl').trans
    (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity [show (0:ℝ) ≤ l by exact_mod_cast hl,unit_pos])
        (add_le_add le_rfl h₀)) unit_pos.le)
  have hHi := (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (add_le_add le_rfl h₁)) unit_pos.le).trans
      (logRemainderUpper_sound u hu₀ hu)
  rw [FastTrans.logPoint,ite_eq_right he,heq,hlog]
  unfold Encloses
  push_cast
  rw [mul_add]
  exact ⟨add_le_add ha.1 hLo,add_le_add ha.2 hHi⟩

theorem fastTrans_logUpperPoint_sound {t : FastTrans} (ht : t.check = true) {x : ℤ}
    (hx : 0 < x) : unit*Real.log ((x:ℝ)/unit) ≤ (t.logUpperPoint x:ℝ) := by
  have h := (fastTrans_logPoint_encloses ht hx).2
  have he : (t.logPoint x).hi = t.logUpperPoint x := by
    unfold FastTrans.logPoint FastTrans.logUpperPoint
    split <;> rfl
  rwa [he] at h

theorem Encloses.fastLog {t : FastTrans} (ht : t.check = true) {a : Bounds} {x : ℝ}
    (ha : Encloses a x) (hl : 0 < a.lo) : Encloses (t.log a) (Real.log x) := by
  have hlo : (a.lo:ℝ)/unit ≤ x := (div_le_iff₀ unit_pos).2 (by linarith only [ha.1])
  have hup : x ≤ (a.hi:ℝ)/unit := (le_div_iff₀ unit_pos).2 (by linarith only [ha.2])
  have hp : 0 < (a.lo:ℝ)/unit := div_pos (by exact_mod_cast hl) unit_pos
  have hpos := hp.trans_le hlo
  have hh : 0 < a.hi := by exact_mod_cast ((div_pos_iff_of_pos_right unit_pos).mp (hpos.trans_le hup))
  have L := (fastTrans_logPoint_encloses ht hl).1.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log hp hlo) unit_pos.le)
  have U := (mul_le_mul_of_nonneg_left (Real.log_le_log hpos hup) unit_pos.le).trans
    (fastTrans_logPoint_encloses ht hh).2
  unfold FastTrans.log
  split_ifs with h
  · rw [←h] at U
    exact ⟨L,U⟩
  · exact ⟨L,U⟩

end OddZetaFour.G46.Analysis
