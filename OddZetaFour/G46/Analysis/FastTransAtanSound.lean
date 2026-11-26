import OddZetaFour.G46.Analysis.AngleTableSound
import OddZetaFour.G46.Analysis.TransRemainders

/-! The angle-addition remainder in the fast arctangent table. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open private atanUnit atanNonneg from OddZetaFour.G46.Certificate.Analytic.FastTrans

private theorem atan_shift {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : y ≤ x) :
    Real.arctan x = Real.arctan y + Real.arctan ((x-y)/(1+y*x)) := by
  have hd : 0 < 1+y*x := by positivity
  have h₁ : y*((x-y)/(1+y*x)) < 1 := by
    rw [←mul_div_assoc,div_lt_one hd]
    nlinarith only [sq_nonneg y]
  have h₂ : (y+(x-y)/(1+y*x))/(1-y*((x-y)/(1+y*x))) = x := by
    apply (div_eq_iff (by linarith : 1-y*((x-y)/(1+y*x)) ≠ 0)).2
    field_simp [hd.ne'] <;> ring
  rw [Real.arctan_add h₁,h₂]

private theorem local_angle_enclosure (a : Bounds) {x : ℝ} (ha : Encloses a x)
    (hx : 0 ≤ x) (h1 : x < 1) :
    let sq := a.square
    let c := sq*a
    let f := sq*c
    let s := sq*f
    Encloses ⟨a.lo-ceilDiv c.hi 3+f.lo/5-ceilDiv s.hi 7,
      a.hi-c.lo/3+ceilDiv f.hi 5⟩ (Real.arctan x) := by
  have hc : Encloses (a.square*a) (x^3) := by simpa only [pow_succ] using ha.square.mul ha
  have hf : Encloses (a.square*(a.square*a)) (x^5) := by
    rw [show (5:ℕ) = 2+3 by decide,pow_add]
    exact ha.square.mul hc
  have hs : Encloses (a.square*(a.square*(a.square*a))) (x^7) := by
    rw [show (7:ℕ) = 2+5 by decide,pow_add]
    exact ha.square.mul hf
  have hc' := hc.divInt (by decide : (0:ℤ)<3)
  have hf' := hf.divInt (by decide : (0:ℤ)<5)
  have hs' := hs.divInt (by decide : (0:ℤ)<7)
  have hL := (ha.sub hc').add hf' |>.sub hs'
  have hU := (ha.sub hc').add hf'
  have hL' := hL.1.trans (mul_le_mul_of_nonneg_left (arctan_polynomial_lower hx h1) unit_pos.le)
  have hU' := (mul_le_mul_of_nonneg_left (arctan_polynomial_upper hx h1) unit_pos.le).trans hU.2
  change ((a.lo + -ceilDiv (a.square*a).hi 3 + (a.square*(a.square*a)).lo/5 +
    -ceilDiv (a.square*(a.square*(a.square*a))).hi 7 : ℤ) : ℝ) ≤ _ at hL'
  change _ ≤ ((a.hi + -((a.square*a).lo/3) +
    ceilDiv (a.square*(a.square*a)).hi 5 : ℤ) : ℝ) at hU'
  exact ⟨by simpa only [sub_eq_add_neg] using hL', by simpa only [sub_eq_add_neg] using hU'⟩

theorem fastTrans_atanUnit_encloses {t : FastTrans} (ht : t.check = true) {x : ℤ}
    (hx : 0 ≤ x) (hu : x ≤ unit) :
    Encloses (atanUnit t x) (Real.arctan ((x:ℝ)/unit)) := by
  let q := 64*x/unit
  let j : ℕ := min 63 q.toNat
  have hq : 0 ≤ q := Int.ediv_nonneg (by positivity) unit_pos_int.le
  have hj : j < 64 := lt_of_le_of_lt (min_le_left ..) (by decide)
  have hJ : (j:ℤ) ≤ q := by
    have h : (j:ℤ) ≤ (q.toNat:ℤ) := by
      exact_mod_cast (show j ≤ q.toNat from min_le_right ..)
    simpa only [Int.toNat_of_nonneg hq] using h
  have hji : (0:ℤ) ≤ j := by positivity
  let n := 64*x-(j:ℤ)*unit
  let d := 64*unit+(j:ℤ)*x
  have hd : 0 < d := add_pos_of_pos_of_nonneg (by positivity [unit_pos_int])
    (mul_nonneg hji hx)
  have hn : 0 ≤ n := by
    have hh := (Int.le_ediv_iff_mul_le unit_pos_int).1 hJ
    exact sub_nonneg.mpr hh
  have hn' : n ≤ unit := by
    by_cases h : q.toNat ≤ 63
    · have he : (j:ℤ) = q := by simp [j,min_eq_right h,Int.toNat_of_nonneg hq]
      have h₁ := Int.lt_ediv_add_one_mul_self (64*x) unit_pos_int
      unfold n
      rw [he]
      linarith only [h₁]
    · have he : j = 63 := min_eq_left (by omega)
      unfold n
      rw [he]
      push_cast
      linarith only [hu]
  let X := (x:ℝ)/unit
  let Y := (j:ℝ)/64
  let R := (n:ℝ)/d
  have hX : 0 ≤ X := div_nonneg (by exact_mod_cast hx) unit_pos.le
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hYX : Y ≤ X := by
    have h := (Int.le_ediv_iff_mul_le unit_pos_int).1 hJ
    apply (div_le_div_iff₀ (by norm_num : (0:ℝ)<64) unit_pos).2
    have hR : (j:ℝ)*unit ≤ 64*(x:ℝ) := by exact_mod_cast h
    exact hR.trans_eq (mul_comm _ _)
  have hr : 0 ≤ R := div_nonneg (by exact_mod_cast hn) (by exact_mod_cast hd.le)
  have hr' : R < 1 := by
    apply (div_lt_one (show (0:ℝ)<d by exact_mod_cast hd)).2
    have h₁ : n < d := by
      have h₂ : unit < 64*unit := by linarith only [unit_pos_int]
      exact hn'.trans_lt (h₂.trans_le (le_add_of_nonneg_right (mul_nonneg hji hx)))
    exact_mod_cast h₁
  have hRem : (X-Y)/(1+Y*X) = R := by
    dsimp [X,Y,R,n,d]
    push_cast
    have hD : (0:ℝ) < 64*(unit:ℝ)+(j:ℝ)*x := by
      have hxR : (0:ℝ) ≤ x := by exact_mod_cast hx
      positivity [unit_pos]
    field_simp [unit_pos.ne',hD.ne'] <;> ring
  change Encloses _ (Real.arctan X)
  rw [atan_shift hX hY hYX,hRem]
  have L := fastTrans_atanAnchor_sound ht hj
  have B := local_angle_enclosure (Bounds.ofRatio n d) (encloses_ofRatio n d hd) hr hr'
  let a := Bounds.ofRatio n d
  let c := a.square*a
  let f := a.square*c
  let s := a.square*f
  let A := t.atanTable.lookup j
  have heq : atanUnit t x =
      A + ⟨a.lo-ceilDiv c.hi 3+f.lo/5-ceilDiv s.hi 7,
        a.hi-c.lo/3+ceilDiv f.hi 5⟩ := by
    change Bounds.mk (A.lo+a.lo-ceilDiv c.hi 3+f.lo/5-ceilDiv s.hi 7)
      (A.hi+a.hi-c.lo/3+ceilDiv f.hi 5) =
        Bounds.mk (A.lo+(a.lo-ceilDiv c.hi 3+f.lo/5-ceilDiv s.hi 7))
          (A.hi+(a.hi-c.lo/3+ceilDiv f.hi 5))
    congr 1 <;> ring
  rw [heq]
  exact L.add B

private theorem atanNonneg_sound {t : FastTrans} (ht : t.check = true) {x : ℤ} (hx : 0 ≤ x) :
    Encloses (atanNonneg t x) (Real.arctan ((x:ℝ)/unit)) := by
  unfold atanNonneg
  split_ifs with H
  · exact fastTrans_atanUnit_encloses ht hx H
  · have hx' : 0 < x := unit_pos_int.trans (lt_of_not_ge H)
    let a := Bounds.ofRatio unit x
    have ha := encloses_ofRatio unit x hx'
    have hlo : 0 ≤ a.lo := Int.ediv_nonneg (mul_nonneg unit_pos_int.le unit_pos_int.le) hx'.le
    have hhi : a.hi ≤ unit := by
      unfold a Bounds.ofRatio ceilDiv
      dsimp
      rw [neg_le]
      apply (Int.le_ediv_iff_mul_le hx').2
      have h := mul_le_mul_of_nonneg_left (le_of_not_ge H) unit_pos_int.le
      nlinarith only [h]
    have hlohi : a.lo ≤ a.hi := by exact_mod_cast ha.1.trans ha.2
    have hl := fastTrans_atanUnit_encloses ht hlo (hlohi.trans hhi)
    have hu := fastTrans_atanUnit_encloses ht (hlo.trans hlohi) hhi
    have h₁ : (a.lo:ℝ)/unit ≤ (unit:ℝ)/x :=
      (div_le_iff₀ unit_pos).2 (by linarith only [ha.1])
    have h₂ : (unit:ℝ)/x ≤ (a.hi:ℝ)/unit :=
      (le_div_iff₀ unit_pos).2 (by linarith only [ha.2])
    have he : Encloses ⟨(atanUnit t a.lo).lo,(atanUnit t a.hi).hi⟩
        (Real.arctan ((unit:ℝ)/x)) :=
      ⟨hl.1.trans (mul_le_mul_of_nonneg_left (Real.arctan_le_arctan_iff.mpr h₁) unit_pos.le),
        (mul_le_mul_of_nonneg_left (Real.arctan_le_arctan_iff.mpr h₂) unit_pos.le).trans hu.2⟩
    have h := ((fastTrans_encloses_pi ht).divInt (by decide : (0:ℤ)<2)).sub he
    have hxR : (0:ℝ) < x := by exact_mod_cast hx'
    have hi : ((unit:ℝ)/x) = ((x:ℝ)/unit)⁻¹ := by rw [inv_div]
    rw [hi,Real.arctan_inv_of_pos (div_pos hxR unit_pos)] at h
    push_cast at h
    have eh : Real.pi/2-(Real.pi/2-Real.arctan ((x:ℝ)/unit)) = Real.arctan ((x:ℝ)/unit) := by ring
    rwa [eh] at h

theorem fastTrans_atanPoint_encloses {t : FastTrans} (ht : t.check = true) (x : ℤ) :
    Encloses (t.atanPoint x) (Real.arctan ((x:ℝ)/unit)) := by
  unfold FastTrans.atanPoint
  split_ifs with h
  · simpa only [Int.cast_neg,neg_div,Real.arctan_neg,neg_neg] using
      (atanNonneg_sound ht (x := -x) (by omega)).neg
  · exact atanNonneg_sound ht (le_of_not_gt h)

theorem Encloses.fastAtan {t : FastTrans} (ht : t.check = true) {a : Bounds} {x : ℝ}
    (ha : Encloses a x) : Encloses (t.atan a) (Real.arctan x) := by
  have hl : (a.lo:ℝ)/unit ≤ x := (div_le_iff₀ unit_pos).2 (by linarith only [ha.1])
  have hu : x ≤ (a.hi:ℝ)/unit := (le_div_iff₀ unit_pos).2 (by linarith only [ha.2])
  have L := (fastTrans_atanPoint_encloses ht a.lo).1.trans
    (mul_le_mul_of_nonneg_left (Real.arctan_le_arctan_iff.mpr hl) unit_pos.le)
  have U := (mul_le_mul_of_nonneg_left (Real.arctan_le_arctan_iff.mpr hu) unit_pos.le).trans
    (fastTrans_atanPoint_encloses ht a.hi).2
  unfold FastTrans.atan
  split_ifs with h
  · rw [←h] at U
    exact ⟨L,U⟩
  · exact ⟨L,U⟩

end OddZetaFour.G46.Analysis
