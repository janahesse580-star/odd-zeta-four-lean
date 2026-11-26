import OddZetaFour.G46.Arithmetic.ShortWindowRate
import OddZetaFour.G46.Certificate.Generated.ArithmeticTotal

/-! The finite middle-band midpoint inequality and its use with an affine majorant. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Certificate
open scoped Interval

def middleMidRate (r : MiddleRow) : ℝ :=
  (fastMiddleNumerator (rowP r) (rowD r) r.fold : ℝ) / rowD r

theorem middle_check_sound {r : MiddleRow} (ok : fastMiddleRow r = true) :
    validInterval (middleLeft r) (middleRight r) = true ∧
    (endpoint (middleRight r)-endpoint (middleLeft r))*middleMidRate r/3220 ≤
      (middleUpper r : ℝ) := by
  have h := of_decide_eq_true ok
  have hw : r.leftNum * r.rightDen < r.rightNum * r.leftDen := by
    have hh := h.2.2.2.1
    exact Nat.sub_pos_iff_lt.mp hh
  have hvalid : validInterval (middleLeft r) (middleRight r) = true := by
    simp [validInterval, middleLeft, middleRight, h.1.ne', h.2.1.ne', hw]
  refine ⟨hvalid,?_⟩
  rw [← widthParts_sound hvalid]
  unfold middleMidRate middleUpper upperRat
  simp only [Rat.cast_divInt,Int.cast_natCast]
  change (rowWidthNum r : ℝ)/(rowWidthDen r : ℝ) *
    ((fastMiddleNumerator (rowP r) (rowD r) r.fold : ℝ)/(rowD r : ℝ))/3220 ≤
      (r.upperNum : ℝ)/(r.upperDen : ℝ)
  have hd : 0 < (rowWidthDen r : ℝ) := by
    exact_mod_cast (Nat.mul_pos h.1 h.2.1 : 0 < rowWidthDen r)
  have hD : 0 < (rowD r : ℝ) := by
    unfold rowD
    push_cast
    positivity
  have hu : 0 < (r.upperDen : ℝ) := by exact_mod_cast h.2.2.1
  rw [div_mul_div_comm,div_div]
  apply (div_le_div_iff₀ (by positivity) hu).2
  have bound : (rowWidthNum r : ℝ) * (fastMiddleNumerator (rowP r) (rowD r) r.fold : ℝ) *
      (r.upperDen : ℝ) ≤ (r.upperNum : ℝ) * (rowWidthDen r : ℝ) * (3220*(rowD r : ℝ)) := by
    exact_mod_cast fastMiddleRow_bound ok
  nlinarith only [bound]

/-- An upper supporting line at the midpoint certifies the integral of a
middle-room rate. In applications the support comes from capped affine layers. -/
theorem middle_integral_le_of_support {r : MiddleRow} (ok : fastMiddleRow r = true)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f MeasureTheory.volume
      (endpoint (middleLeft r)) (endpoint (middleRight r)))
    (u v : ℝ)
    (hmid : u*((endpoint (middleLeft r)+endpoint (middleRight r))/2)+v ≤ middleMidRate r)
    (hsupport : ∀ x ∈ Set.Ioo (endpoint (middleLeft r)) (endpoint (middleRight r)),
      f x ≤ u*x+v) :
    (∫ x in endpoint (middleLeft r)..endpoint (middleRight r), f x)/3220 ≤
      (middleUpper r : ℝ) := by
  obtain ⟨hvalid,hbudget⟩ := middle_check_sound ok
  have hab := (validInterval_sound hvalid).2.2
  have hc : Continuous (fun x : ℝ => u*x+v) := by fun_prop
  calc
    _ ≤ (∫ x in endpoint (middleLeft r)..endpoint (middleRight r), u*x+v)/3220 :=
      div_le_div_of_nonneg_right
        (intervalIntegral.integral_mono_on_of_le_Ioo hab.le hf (hc.intervalIntegrable _ _) hsupport)
        (by norm_num)
    _ ≤ _ := by
      rw [integral_affine_exact]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmid (sub_nonneg.mpr hab.le))
        (by norm_num)).trans hbudget

theorem middleBand_cover {P : ℝ} (hl : 11/20 < P) (hu : P ≤ 25) :
    ∃ r ∈ middleBandRows, endpoint (middleLeft r) < P ∧ P ≤ endpoint (middleRight r) :=
  checkBandChain_find middleLeft middleRight middleBandRows_chain
    (by simpa [endpoint] using hl) (by simpa [endpoint] using hu)

end OddZetaFour.G46.Arithmetic
