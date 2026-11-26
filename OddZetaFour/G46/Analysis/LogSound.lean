import OddZetaFour.G46.Analysis.LogSeriesSound
import OddZetaFour.G46.Analysis.LogReduction

/-! Real soundness of the reference logarithm used by the frozen certificate. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open private atanhLog zero from OddZetaFour.G46.Certificate.Analytic.Bounds

theorem ratio_atanh_encloses {n d : ℤ} (hd : 0 < d) (hl : d ≤ n) (hu : n ≤ 2*d) :
    Encloses (atanhLog (Bounds.ofRatio (n-d) (n+d))) (Real.log ((n:ℝ)/d)) := by
  have hnd : 0 < n+d := by omega
  let t : ℝ := (↑(n-d):ℝ)/↑(n+d)
  have hD : (0:ℝ) < d := by exact_mod_cast hd
  have hN : (0:ℝ) < n := by exact_mod_cast hd.trans_le hl
  have hsum : 0 < (n:ℝ)+d := add_pos hN hD
  have hdn : (d:ℝ) ≤ n := by exact_mod_cast hl
  have hnu : (n:ℝ) ≤ 2*d := by exact_mod_cast hu
  have h_t : 0 ≤ t := by
    dsimp [t]
    push_cast
    positivity
  have h_t' : t ≤ 1/3 := by
    dsimp [t]
    push_cast
    apply (div_le_iff₀ hsum).2
    linarith
  have he : (1+t)/(1-t) = (n:ℝ)/d := by
    have hout : 1-t ≠ 0 := by linarith
    apply (div_eq_iff hout).2
    dsimp [t]
    push_cast
    field_simp [hsum.ne',hD.ne']
    ring
  rw [←he]
  exact atanh_series_encloses (encloses_ofRatio _ _ hnd) h_t h_t'

theorem logPoint_encloses {ln2 : Bounds} (h₂ : Encloses ln2 (Real.log 2))
    {x : ℤ} (hx : 0 < x) :
    Encloses (Bounds.logPoint ln2 x) (Real.log ((x:ℝ)/unit)) := by
  obtain ⟨hd,hl,hu,he⟩ := reduceLog_sound x hx
  let r := reduceLog x
  by_cases hxu : x = unit
  · subst x
    simp [Bounds.logPoint, Encloses, unit_pos.ne', zero, Bounds.point]
  have hlog : Real.log ((x:ℝ)/unit) = (r.e:ℝ)*Real.log 2+Real.log ((r.num:ℝ)/r.den) := by
    have hn : (0:ℝ)<r.num := by exact_mod_cast hd.trans_le hl
    have hd' : (0:ℝ)<r.den := by exact_mod_cast hd
    rw [he,Real.log_mul (by positivity : (2:ℝ)^r.e ≠ 0) (div_pos hn hd').ne',
      Real.log_zpow]
  have hb : Bounds.logPoint ln2 x =
      ln2.scale r.e + atanhLog (Bounds.ofRatio (r.num-r.den) (r.num+r.den)) := by
    unfold Bounds.logPoint
    rw [ite_eq_right hxu]
    let e := if belowDyadic x (initialLogExponent x) then initialLogExponent x-1
      else initialLogExponent x
    change (match (if e < 0 then (x*(2:ℤ)^e.natAbs,unit)
        else (x,unit*(2:ℤ)^e.natAbs)) with
      | (n,d) => ln2.scale e + atanhLog (Bounds.ofRatio (n-d) (n+d))) = _
    have hr : r = if e < 0 then ⟨e,x*(2:ℤ)^e.natAbs,unit⟩
      else ⟨e,x,unit*(2:ℤ)^e.natAbs⟩ := rfl
    rw [hr]
    split_ifs <;> rfl
  rw [hlog,hb]
  simpa only [mul_comm (r.e:ℝ)] using
    (h₂.scale r.e).add (ratio_atanh_encloses hd hl hu.le)

theorem Encloses.ln {a ln2 : Bounds} {x : ℝ} (ha : Encloses a x)
    (hlo : 0 < a.lo) (h₂ : Encloses ln2 (Real.log 2)) :
    Encloses (a.ln ln2) (Real.log x) := by
  have ha' : (a.lo:ℝ)/unit ≤ x ∧ x ≤ (a.hi:ℝ)/unit := by
    exact ⟨(div_le_iff₀ unit_pos).2 (by linarith [ha.1]),
      (le_div_iff₀ unit_pos).2 (by linarith [ha.2])⟩
  have hp : 0 < (a.lo:ℝ)/unit := div_pos (by exact_mod_cast hlo) unit_pos
  have hx := hp.trans_le ha'.1
  have hhi : 0 < a.hi := by
    exact_mod_cast (div_pos_iff_of_pos_right unit_pos).mp (hx.trans_le ha'.2)
  have hL := logPoint_encloses h₂ hlo
  have hU := logPoint_encloses h₂ hhi
  have hbl := hL.1.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hp ha'.1) unit_pos.le)
  have hbu := (mul_le_mul_of_nonneg_left (Real.log_le_log hx ha'.2) unit_pos.le).trans hU.2
  unfold Bounds.ln
  split_ifs with he
  · change ((Bounds.logPoint ln2 a.lo).lo:ℝ) ≤ _ ∧ _ ≤ ((Bounds.logPoint ln2 a.lo).hi:ℝ)
    rw [← he] at hbu
    exact ⟨hbl,hbu⟩
  · exact ⟨hbl,hbu⟩

end OddZetaFour.G46.Analysis

