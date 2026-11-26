import OddZetaFour.G46.Arithmetic.MiddleRoomProfile
import OddZetaFour.G46.Stage3A

/-! The certified midpoint and its affine support bound the actual middle
prime cost, up to a constant per prime. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Certificate Filter

attribute [local irreducible] middleSweepBins middleBandRows fastMiddleNumerator

private theorem middleRoomMidpoint_ratio (r : MiddleRow) (hr : r ∈ middleBandRows) :
    (rowP r : ℝ)/rowD r = (endpoint (middleLeft r)+endpoint (middleRight r))/2 := by
  have h := (middle_check_sound (checkedFastMiddle_row middleBandRows_checked hr)).1
  obtain ⟨ha,hb,_⟩ := validInterval_sound h
  have ha' : (r.leftDen : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (r.rightDen : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold rowP rowD rowWidthDen endpoint middleLeft middleRight
  push_cast
  field_simp <;> ring

private def middleRoomMidpoint (r : MiddleRow) (hr : r∈middleBandRows) :
    ShortRoomGrid (middleLeft r) (middleRight r) := by
  have ho := checkedFastMiddle_row middleBandRows_checked hr
  have ok := of_decide_eq_true ho
  have hv := (middle_check_sound ho).1
  have hab := (validInterval_sound hv).2.2
  have hP : 0 < rowP r := ok.2.2.2.2.1
  have hDl : 0 < r.leftDen := ok.1
  have hDr : 0 < r.rightDen := ok.2.1
  have hD : 0 < rowD r := by unfold rowD rowWidthDen; positivity
  refine ⟨rowP r,rowD r,by exact_mod_cast hP,by exact_mod_cast hD,?_,?_,?_⟩
  · refine ⟨((r.leftNum*r.rightDen+r.rightNum*r.leftDen : ℕ) : ℤ),?_⟩
    simp [rowP]
  · refine ⟨2*(rowWidthDen r : ℤ),?_⟩
    push_cast [rowD]
    ring
  · push_cast
    rw [middleRoomMidpoint_ratio r hr]
    exact ⟨by linarith only [hab],by linarith only [hab]⟩

private theorem middleFoldCharge_scale_four (p n : ℕ) (hp : 0 < p) (hn : 0 < n)
    (q : Option ℕ) :
    (middleFoldCharge (4*p) (4*n) q : ℝ) = 4*middleFoldCharge p n q := by
  have h := middleBasisRate_at_scale p n q hp hn
  have h' := middleBasisRate_at_scale (4*p) (4*n) q (by positivity) (by positivity)
  have hK : 140*(4*n)/(4*p) = 140*n/p := by
    rw [show 140*(4*n) = 4*(140*n) by ring, Nat.mul_div_mul_left _ _ (by decide : 0<4)]
  rw [hK] at h'
  have hP : ((4*p : ℕ) : ℝ)/((4*n : ℕ) : ℝ) = (p : ℝ)/n := by
    push_cast
    exact mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)
  rw [hP] at h'
  push_cast at h'
  linarith only [h,h']

theorem middleWindowPointwise_actual : MiddleWindowPointwise := by
  intro r hr
  let R := middleRoomMidpoint r hr
  let cutoff := middleHistogramCutoff (70*rowD r) (middleSweepBins (rowP r) (rowD r) r.fold)
  have hc := middle_room_frequencies_checked hr
  obtain ⟨u,v,hf⟩ := middleRoomProfile_affine R r.fold cutoff
  have hR : (R.p : ℝ)/(R.D : ℝ) = (endpoint (middleLeft r)+endpoint (middleRight r))/2 := by
    change (((rowP r : ℕ) : ℤ) : ℝ)/(((rowD r : ℕ) : ℤ) : ℝ) = _
    push_cast
    exact middleRoomMidpoint_ratio r hr
  have hmid : middleRoomProfile R r.fold cutoff ((R.p:ℝ)/(R.D:ℝ)) = middleMidRate r := by
    have h := middleRoomProfile_at_grid hc R R r.fold cutoff
    have he :
        (rowD r : ℝ)*middleRoomProfile R r.fold cutoff ((R.p:ℝ)/(R.D:ℝ)) =
          70*(rowD r : ℝ)*cutoff + middleFoldCharge (rowP r) (rowD r) r.fold +
            middleHistogramExcess cutoff (middleSweepBins (rowP r) (rowD r) r.fold) := by
      simpa only [R,middleRoomMidpoint,Int.toNat_natCast,Int.cast_natCast] using h
    have H : (fastMiddleNumerator (rowP r) (rowD r) r.fold : ℝ) =
          (middleFoldCharge (rowP r) (rowD r) r.fold : ℝ) +
            70*(rowD r : ℝ)*cutoff+
            middleHistogramExcess cutoff (middleSweepBins (rowP r) (rowD r) r.fold) := by
      rw [fastMiddleNumerator_eq_dual]
      simp only [cutoff,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring
    have hd : 0 < (rowD r : ℝ) := by
      have hDInt : (0 : ℤ) < (rowD r : ℤ) := R.hD
      exact_mod_cast hDInt
    unfold middleMidRate
    apply (eq_div_iff hd.ne').2
    linarith only [he,H]
  refine ⟨u,v,34000000,by norm_num,?_,?_,?_⟩
  · rw [← hR,← hf,hmid]
  · intro x hx
    rw [← hf]
    exact middleRoomProfile_nonneg hc R r.fold cutoff hx
  · filter_upwards [eventually_ge_atTop (1000 : ℕ)] with n hn
    intro p hprime hP
    letI : Fact p.Prime := ⟨hprime⟩
    have hp := hprime.pos
    have hn₀ : 0 < n := by omega
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hleft : (11/20 : ℝ) ≤ endpoint (middleLeft r) := by
      simpa [endpoint] using (chain_row_bounds middleLeft middleRight middleBandRows_chain hr).1
    have hl : (1/2 : ℝ) < (p:ℝ)/n := by linarith only [hP.1,hleft]
    have hnP : n ≤ 2*p := by
      have H := (lt_div_iff₀ hnR).1 hl
      exact_mod_cast (show (n:ℝ) ≤ 2*(p:ℝ) by linarith only [H])
    have hp2 : 2 < p := by omega
    have hp3 : 280 < p := by omega
    have hs : 140*n < p^2 :=
      (show 140*n ≤ 280*p by omega).trans_lt (by
        nlinarith only [Nat.mul_lt_mul_of_pos_right hp3 hp])
    let G : ShortRoomGrid (middleLeft r) (middleRight r) := ⟨4*(p:ℤ), 4*(n:ℤ),
      by positivity,by positivity,dvd_mul_right _ _,dvd_mul_right _ _,by
        push_cast
        rw [mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]
        exact hP⟩
    have hG := middleRoomProfile_at_grid hc R G r.fold cutoff
    have hiP : (4*(p:ℤ)).toNat = 4*p := by
      rw [Int.toNat_mul (by decide : (0 : ℤ) ≤ 4) (Int.natCast_nonneg _),Int.toNat_natCast] <;> rfl
    have hiN : (4*(n:ℤ)).toNat = 4*n := by
      rw [Int.toNat_mul (by decide : (0 : ℤ) ≤ 4) (Int.natCast_nonneg _),Int.toNat_natCast] <;> rfl
    have hG' :
        4*(n:ℝ)*middleRoomProfile R r.fold cutoff ((p:ℝ)/n) =
          70*(4*(n:ℝ))*cutoff+(middleFoldCharge (4*p) (4*n) r.fold : ℝ)+
            middleHistogramExcess cutoff (middleSweepBins (4*p) (4*n) r.fold) := by
      simpa only [G,hiP,hiN,Int.cast_mul,Int.cast_ofNat,
        Int.cast_natCast,mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)] using hG
    rw [middleFoldCharge_scale_four p n hp hn₀ r.fold] at hG'
    have h₁ := signedPrimeExponent_le_middleObserved n p hp hp2 hs r.fold cutoff
    have h₂ := middleObservedPenalty_sum_le n p hp hp2 (by omega) hnP r.fold cutoff
    have h₂' : 4*(∑ a : Fin (p/2+1), (middleObservedPenalty n p hp a r.fold cutoff : ℝ)) ≤
        (middleHistogramExcess cutoff (middleSweepBins (4*p) (4*n) r.fold) : ℝ)+136000000 := by
      exact_mod_cast h₂
    unfold fourRank at h₁
    push_cast at h₁
    rw [← hf]
    linarith only [hG',h₁,h₂']

theorem middle_window_rate : IsBandRate (11/20) 25 middleBudget :=
  middleRate_of_pointwise middleWindowPointwise_actual

end OddZetaFour.G46.Arithmetic
