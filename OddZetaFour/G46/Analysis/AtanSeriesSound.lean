import OddZetaFour.G46.Analysis.IntervalSound
import OddZetaSix.SixRationalBounds
import Batteries.Tactic.OpenPrivate

/-! Real soundness of the alternating reference series for arctangent. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic Finset
open private atanSmall zero from OddZetaFour.G46.Certificate.Analytic.Bounds

private noncomputable def atanTerm (x : ℝ) (j : ℕ) : ℝ :=
  (-1:ℝ)^j * x^(2*j+1)/(2*(j:ℝ)+1)

private theorem atan_fold (a : Bounds) (x : ℝ) (ha : Encloses a x)
    (m j : ℕ) (t s : Bounds) (v : ℝ)
    (ht : Encloses t (x^(2*j+1))) (hs : Encloses s v) :
    Encloses (((List.range' j m).foldl (fun (u,b) k =>
      let v := u.divInt (2*(k:ℤ)+1)
      (u*a.square,if k%2=0 then b+v else b-v)) (t,s)).2)
      (v+((List.range' j m).map (atanTerm x)).sum) := by
  induction m generalizing j t s v with
  | zero => simpa using hs
  | succ m ih =>
    rw [List.range'_succ,List.foldl_cons,List.map_cons,List.sum_cons,←add_assoc]
    have ht' : Encloses (t*a.square) (x^(2*(j+1)+1)) := by
      have he : 2*(j+1)+1 = (2*j+1)+2 := by omega
      rw [he,pow_add]
      exact ht.mul ha.square
    have hden : 0 < 2*(j:ℤ)+1 := by positivity
    have hj := ht.divInt hden
    push_cast at hj
    apply ih (j+1) _ _ _ ht'
    obtain h | h := Nat.even_or_odd j
    · simpa [atanTerm,Nat.even_iff.mp h,h.neg_one_pow] using hs.add hj
    · simpa [atanTerm,Nat.odd_iff.mp h,h.neg_one_pow,sub_eq_add_neg,neg_div] using hs.sub hj

theorem arctan_even_bounds {x : ℝ} (hx : 0 ≤ x) (h1 : x < 1) (m : ℕ) :
    (∑ j ∈ range (2*m), atanTerm x j) ≤ Real.arctan x ∧
      Real.arctan x ≤ (∑ j ∈ range (2*m), atanTerm x j)+x^(4*m+1)/(4*(m:ℝ)+1) := by
  have hin := (Real.hasSum_arctan (x:=x) (by rwa [Real.norm_eq_abs,abs_of_nonneg hx])).tendsto_sum_nat
  have hm : Antitone (fun i : ℕ => x^(2*i+1)/(2*(i:ℝ)+1)) := by
    intro i j hij
    apply div_le_div₀ (by positivity) (pow_le_pow_of_le_one hx h1.le (by omega)) (by positivity)
    exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega)
  have hi := hm.alternating_series_le_tendsto
    (by simpa [div_eq_mul_inv,mul_assoc] using hin) m
  have hs := hm.tendsto_le_alternating_series
    (by simpa [div_eq_mul_inv,mul_assoc] using hin) m
  rw [sum_range_succ] at hs
  have he : 2*(2*m)+1 = 4*m+1 := by omega
  refine ⟨by simpa [atanTerm, div_eq_mul_inv,mul_assoc] using hi,?_⟩
  have hd : 2*(2*(m:ℝ))+1 = 4*(m:ℝ)+1 := by ring
  simpa [atanTerm,div_eq_mul_inv,mul_assoc,he,pow_mul,hd] using hs

private theorem atan_even_error {x : ℝ} (hx : |x| ≤ 11/20) :
    |Real.arctan x-(∑ j ∈ range 36, atanTerm x j)| ≤ (11/20:ℝ)^73/73 := by
  have hor (y : ℝ) (hn : 0 ≤ y) (hy : y ≤ 11/20) :
      |Real.arctan y-(∑ j ∈ range 36, atanTerm y j)| ≤ (11/20:ℝ)^73/73 := by
    have h := arctan_even_bounds hn (by linarith) 18
    norm_num at h
    rw [abs_of_nonneg (sub_nonneg.mpr h.1)]
    have ht := div_le_div_of_nonneg_right (pow_le_pow_left₀ hn hy 73) (by norm_num : (0:ℝ) ≤ 73)
    linarith only [h.2,ht]
  by_cases hp : 0 ≤ x
  · rw [abs_of_nonneg hp] at hx
    exact hor x hp hx
  · rw [abs_of_neg (lt_of_not_ge hp)] at hx
    have h := hor (-x) (by linarith) hx
    have hs : (∑ j ∈ range 36, atanTerm (-x) j) =
        -(∑ j ∈ range 36, atanTerm x j) := by
      rw [←sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      unfold atanTerm
      rw [(show Odd (2*j+1) from ⟨j,by omega⟩).neg_pow]
      ring
    have H : |(∑ j ∈ range 36, atanTerm x j)-Real.arctan x| ≤ (11/20:ℝ)^73/73 := by
      simpa only [Real.arctan_neg,hs,neg_sub_neg] using h
    rwa [abs_sub_comm] at H

theorem atanSmall_encloses {a : Bounds} {x : ℝ} (ha : Encloses a x)
    (hx : |x| ≤ 11/20) : Encloses (atanSmall a) (Real.arctan x) := by
  have h := atan_fold a x ha 36 0 a (Bounds.point 0) 0
    (by simpa using ha) (by simp [Encloses,Bounds.point])
  rw [←List.range_eq_range',zero_add,←List.sum_toFinset _ List.nodup_range,
    List.toFinset_range] at h
  have htail := abs_le.mp (atan_even_error hx)
  have hs : (unit:ℝ)*((11/20:ℝ)^73/73) ≤ 1 := by norm_num [unit]
  have hL := (mul_le_mul_of_nonneg_left htail.1 unit_pos.le)
  have hU := (mul_le_mul_of_nonneg_left htail.2 unit_pos.le).trans hs
  let K := ((List.range 36).foldl (fun (u,b) k =>
    let v := u.divInt (2*(k:ℤ)+1)
    (u*a.square,if k%2=0 then b+v else b-v)) (a,Bounds.point 0)).2
  have hK : Encloses K (∑ j ∈ range 36, atanTerm x j) := h
  change (↑(K.lo-1):ℝ) ≤ (unit:ℝ)*Real.arctan x ∧
    (unit:ℝ)*Real.arctan x ≤ (↑(K.hi+1):ℝ)
  rw [mul_neg,mul_sub] at hL
  rw [mul_sub] at hU
  push_cast
  constructor
  · linarith only [hK.1,hL,hs]
  · linarith only [hK.2,hU]

theorem piBounds_encloses : Encloses Bounds.piBounds Real.pi := by
  have ha := atanSmall_encloses (encloses_ofRatio 1 5 (by decide)) (by norm_num)
  have hb := atanSmall_encloses (encloses_ofRatio 1 239 (by decide)) (by norm_num)
  have H := (ha.scale 16).sub (hb.scale 4)
  have h : Real.arctan (1/5) * 16 - Real.arctan (1/239) * 4 = Real.pi := by
    have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
    rw [←one_div,←one_div] at hm
    linarith only [hm]
  push_cast at H
  rw [h] at H
  exact H

end OddZetaFour.G46.Analysis
