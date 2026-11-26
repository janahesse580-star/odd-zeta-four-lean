import OddZetaFour.G46.Arithmetic.HighSiteGrid
import OddZetaFour.G46.Arithmetic.HighWindowSummation

/-! Identify the explicit high-prime interval lengths with the nine
frozen room profiles. -/

noncomputable section

open Finset

namespace OddZetaFour.G46.Arithmetic

open Certificate

def highBoxLayerRateRat (j : ℤ) (P : ℚ) : ℚ :=
  ∑ iz : Fin 7 × Fin 3,
    max 0 (min (highPoleHi iz.1 : ℚ) (P-highZeroLo iz.2) -
      max (highPoleLo iz.1 : ℚ) (P-highZeroHi iz.2)) *
      highBoxSlots (highPoleSize iz.1) iz.2.val j

private theorem highBoxLayerRateRat_cast (j : ℤ) (P : ℚ) :
    (highBoxLayerRateRat j P : ℝ) = highBoxLayerRate j (P : ℝ) := by
  unfold highBoxLayerRateRat highBoxLayerRate highBoxWidth
  push_cast [Rat.cast_max, Rat.cast_min]
  rfl

def highQuarterPair (r : HighRow) (k : ℕ) : ℤ × ℤ :=
  let x := r.a.num*r.b.den
  let y := r.b.num*r.a.den
  let D := highRowScale r
  let p : Int := (2*(3*x+y) : Nat)
  let q : Int := (2*(x+3*y) : Nat)
  let j := (k : ℤ)+1
  (highHeight p D j (criticalHighSegments p D),highHeight q D j (criticalHighSegments q D))

theorem highQuarterHeights_eq_map (r : HighRow) :
    highQuarterHeights r = (List.range 14).map (highQuarterPair r) := rfl

private def highRowChecks (r : HighRow) : Bool :=
  let a : ℚ := (r.a.num : ℚ)/r.a.den
  let b : ℚ := (r.b.num : ℚ)/r.b.den
  let D : ℚ := highRowScale r
  decide (r.a.den > 0 ∧ r.b.den > 0 ∧ a<b ∧
    ∃ k : Fin 54, (k.val : ℚ) ≤ a ∧ b ≤ (k.val : ℚ)+1) &&
    (List.range 14).all fun k =>
      let uv := highQuarterPair r k
      decide ((uv.1 : ℚ)/D = highBoxLayerRateRat ((k : ℤ)+1) ((3*a+b)/4) ∧
        (uv.2 : ℚ)/D = highBoxLayerRateRat ((k : ℤ)+1) ((a+3*b)/4))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem highRowChecks_checked : highRows.all highRowChecks = true := by
  decide +kernel

private theorem highRoom_data (r : HighRow) (hr : r ∈ highRows) :
    (0 < r.a.den ∧ 0 < r.b.den ∧ endpoint r.a < endpoint r.b) ∧
    ∃ k : ℕ, (k:ℝ) ≤ endpoint r.a ∧ endpoint r.b ≤ (k:ℝ)+1 := by
  have h := List.all_eq_true.mp highRowChecks_checked r hr
  simp only [highRowChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ha,hb,hab,k,hka,hkb⟩ := h.1
  have hcast (e : Endpt) : (((e.num : ℚ)/e.den : ℚ) : ℝ) = endpoint e := by
    simp [endpoint, Rat.cast_div]
  refine ⟨⟨ha,hb,?_⟩,⟨k.val,?_,?_⟩⟩
  · rw [← hcast r.a, ← hcast r.b]
    exact_mod_cast hab
  · rw [← hcast r.a]
    exact_mod_cast hka
  · rw [← hcast r.b]
    exact_mod_cast hkb

private theorem highQuarterPair_cast (r : HighRow) (hr : r ∈ highRows)
    (k : ℕ) (hk : k < 14) :
    let uv := highQuarterPair r k
    let D := (highRowScale r : ℝ)
    let a := endpoint r.a
    let b := endpoint r.b
    (uv.1 : ℝ)/D = highBoxLayerRate ((k : ℤ)+1) ((3*a+b)/4) ∧
      (uv.2 : ℝ)/D = highBoxLayerRate ((k : ℤ)+1) ((a+3*b)/4) := by
  have h := List.all_eq_true.mp highRowChecks_checked r hr
  simp only [highRowChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  have hv := of_decide_eq_true (List.all_eq_true.mp h.2 k (List.mem_range.mpr hk))
  have hc (e : Endpt) : (((e.num : ℚ)/e.den : ℚ) : ℝ) = endpoint e := by simp [endpoint]
  dsimp only
  constructor
  · have h := congrArg (fun x : ℚ => (x : ℝ)) hv.1
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_add,
      highBoxLayerRateRat_cast, ← hc, Rat.cast_natCast] using h
  · have h := congrArg (fun x : ℚ => (x : ℝ)) hv.2
    simpa only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_add,
      highBoxLayerRateRat_cast, ← hc, Rat.cast_natCast] using h

set_option maxHeartbeats 1500000 in
private theorem interval_overlap (l h a b x : ℝ) (hl : l ≤ h) (ha : a ≤ b) :
    max 0 (min h (x-a) - max l (x-b)) =
      max 0 (x-(a+l)) - max 0 (x-(a+h)) -
        max 0 (x-(b+l)) + max 0 (x-(b+h)) := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

private def IsAffineOnHigh (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ u v : ℝ, ∀ x ∈ Set.Icc a b, f x = u*x+v

private theorem affine_add {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsAffineOnHigh a b f) (hg : IsAffineOnHigh a b g) :
    IsAffineOnHigh a b (fun x => f x+g x) := by
  obtain ⟨u,v,huv⟩ := hf
  obtain ⟨r,s,hrs⟩ := hg
  refine ⟨u+r,v+s,fun x hx => ?_⟩
  dsimp only
  rw [huv x hx, hrs x hx]
  ring

private theorem affine_sub {a b : ℝ} {f g : ℝ → ℝ}
    (hf : IsAffineOnHigh a b f) (hg : IsAffineOnHigh a b g) :
    IsAffineOnHigh a b (fun x => f x-g x) := by
  obtain ⟨u,v,huv⟩ := hf
  obtain ⟨r,s,hrs⟩ := hg
  refine ⟨u-r,v-s,fun x hx => ?_⟩
  dsimp only
  rw [huv x hx, hrs x hx]
  ring

private theorem affine_mul {a b : ℝ} {f : ℝ → ℝ} (hf : IsAffineOnHigh a b f) (c : ℝ) :
    IsAffineOnHigh a b (fun x => f x*c) := by
  obtain ⟨u,v,huv⟩ := hf
  refine ⟨u*c,v*c,fun x hx => ?_⟩
  dsimp only
  rw [huv x hx]
  ring

private theorem affine_finset_sum {ι : Type*} {a b : ℝ} (S : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ S, IsAffineOnHigh a b (f i)) :
    IsAffineOnHigh a b (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,fun x hx => by simp⟩
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact affine_add (hf i (mem_insert_self _ _))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

private theorem affine_hinge {a b : ℝ} {k : ℕ} (ha : (k : ℝ) ≤ a)
    (hb : b ≤ (k : ℝ)+1) (m : ℕ) :
    IsAffineOnHigh a b (fun x => max 0 (x-(m : ℝ))) := by
  by_cases hm : m ≤ k
  · refine ⟨1,-(m:ℝ),fun x hx => ?_⟩
    have hm' : (m:ℝ) ≤ k := by exact_mod_cast hm
    dsimp only
    rw [max_eq_right (show 0 ≤ x-(m:ℝ) by linarith [hm',hx.1]), one_mul]
    ring
  · refine ⟨0,0,fun x hx => ?_⟩
    have hm' : ((k+1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (show k+1 ≤ m by omega)
    push_cast at hm'
    dsimp only
    rw [max_eq_left (show x-(m:ℝ) ≤ 0 by linarith [hm',hx.2]), zero_mul, add_zero]

private theorem highBoxLayerRate_affine (r : HighRow) (hr : r ∈ highRows) (j : ℤ) :
    IsAffineOnHigh (endpoint r.a) (endpoint r.b) (highBoxLayerRate j) := by
  obtain ⟨_,k,ha,hb⟩ := highRoom_data r hr
  unfold highBoxLayerRate
  apply affine_finset_sum
  intro iz _
  apply affine_mul
  have hPole' (i : Fin 7) : highPoleLo i ≤ highPoleHi i := by
    fin_cases i <;> decide +kernel
  have hPole := hPole' iz.1
  have hZero' (z : Fin 3) : highZeroLo z ≤ highZeroHi z := by
    fin_cases z <;> decide +kernel
  have hZero := hZero' iz.2
  have he : highBoxWidth iz.1 iz.2 = fun x : ℝ =>
      max 0 (x-((highZeroLo iz.2+highPoleLo iz.1 : ℕ) : ℝ)) -
      max 0 (x-((highZeroLo iz.2+highPoleHi iz.1 : ℕ) : ℝ)) -
      max 0 (x-((highZeroHi iz.2+highPoleLo iz.1 : ℕ) : ℝ)) +
      max 0 (x-((highZeroHi iz.2+highPoleHi iz.1 : ℕ) : ℝ)) := by
    funext x
    unfold highBoxWidth
    push_cast
    apply interval_overlap
    · exact_mod_cast hPole
    · exact_mod_cast hZero
  rw [he]
  exact affine_add (affine_sub (affine_sub (affine_hinge ha hb _) (affine_hinge ha hb _))
    (affine_hinge ha hb _)) (affine_hinge ha hb _)

private theorem highBoxLayerRate_eq_interpolation (r : HighRow) (hr : r ∈ highRows)
    (k : ℕ) (hk : k < 14) {P : ℝ} (hP : P ∈ Set.Icc (endpoint r.a) (endpoint r.b)) :
    let uv := highQuarterPair r k
    let D := (highRowScale r : ℝ)
    affineEndpoints (endpoint r.a) (endpoint r.b) ((3*(uv.1:ℝ)-uv.2)/(2*D))
        ((3*(uv.2:ℝ)-uv.1)/(2*D)) P = highBoxLayerRate ((k : ℤ)+1) P := by
  let a := endpoint r.a
  let b := endpoint r.b
  let D := (highRowScale r : ℝ)
  let uv := highQuarterPair r k
  let u := (uv.1 : ℝ)
  let v := (uv.2 : ℝ)
  obtain ⟨⟨hda,hdb,hab⟩,_⟩ := highRoom_data r hr
  have hD : 0 < D := by
    dsimp [D, highRowScale]
    push_cast
    positivity
  obtain ⟨c,d,hcd⟩ := highBoxLayerRate_affine r hr ((k:ℤ)+1)
  have h₁ : (3*a+b)/4 ∈ Set.Icc a b := by
    have h : a < b := hab
    constructor <;> linarith
  have h₂ : (a+3*b)/4 ∈ Set.Icc a b := by
    have h : a < b := hab
    constructor <;> linarith
  obtain ⟨hu,hv⟩ := highQuarterPair_cast r hr k hk
  change u/D = highBoxLayerRate ((k:ℤ)+1) ((3*a+b)/4) at hu
  change v/D = highBoxLayerRate ((k:ℤ)+1) ((a+3*b)/4) at hv
  rw [hcd _ h₁] at hu
  rw [hcd _ h₂] at hv
  have hleft : (3*u-v)/(2*D) = c*a+d := by
    rw [show (3*u-v)/(2*D) = (3*(u/D)-v/D)/2 by ring, hu,hv]
    ring
  have hright : (3*v-u)/(2*D) = c*b+d := by
    rw [show (3*v-u)/(2*D) = (3*(v/D)-u/D)/2 by ring,hu,hv]
    ring
  change affineEndpoints a b ((3*u-v)/(2*D)) ((3*v-u)/(2*D)) P = _
  rw [hleft,hright,hcd P hP]
  unfold affineEndpoints
  have hdif : b-a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (show a<b from hab))
  field_simp [hdif]
  ring

private theorem sum_list_range_map {α : Type*} [AddCommMonoid α] (f : ℕ → α) (h : ℕ) :
    ((List.range h).map f).sum = ∑ k ∈ range h, f k := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ,ih]
    simp

private theorem highRoomRate_eq_sum_boxes (r : HighRow) (hr : r ∈ highRows) {P : ℝ}
    (hP : P ∈ Set.Icc (endpoint r.a) (endpoint r.b)) :
    highRowRate r P = ∑ k ∈ range 14, min 70 (highBoxLayerRate ((k : ℤ)+1) P) := by
  unfold highRowRate
  dsimp only
  rw [highQuarterHeights_eq_map, List.map_map]
  simp only [Function.comp_def]
  have he : ∀ k ∈ List.range 14,
      ((fun uv : ℤ × ℤ => min 70 (affineEndpoints (endpoint r.a) (endpoint r.b)
        ((3*(uv.1 : ℝ)-uv.2)/(2*(highRowScale r : ℝ)))
        ((3*(uv.2 : ℝ)-uv.1)/(2*(highRowScale r : ℝ))) P))
        (highQuarterPair r k)) = min 70 (highBoxLayerRate ((k : ℤ)+1) P) := by
    intro k hk
    dsimp only
    rw [highBoxLayerRate_eq_interpolation r hr k (List.mem_range.mp hk) hP]
  rw [List.map_congr_left he, sum_list_range_map]

private theorem highObservedCost_le_row (n p : ℕ) (hp : 0 < p) (hn : 0 < n)
    (hpL : 46*n < p) (r : HighRow) (hr : r ∈ highRows)
    (hP : (p : ℝ)/(n : ℝ) ∈ Set.Icc (endpoint r.a) (endpoint r.b)) :
    (highObservedCost n p hp : ℝ) ≤ (n : ℝ)*highRowRate r ((p : ℝ)/n)+1470 := by
  have hN : (0:ℝ) ≤ n := by positivity
  rw [highRoomRate_eq_sum_boxes r hr hP]
  have hBij : ∀ (f : ℤ → ℝ), (∑ j ∈ Icc (1 : ℤ) 14, f j) =
      ∑ k ∈ range 14, f ((k : ℤ)+1) := by
    intro f
    symm
    apply Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ)+1)
    · intro k hk
      have hk' := mem_range.mp hk
      exact mem_Icc.mpr (by omega)
    · intro x hx y hy he
      omega
    · intro j hj
      have hj' := mem_Icc.mp hj
      let k := (j-1).toNat
      refine ⟨k,mem_range.mpr (by dsimp [k]; omega),by dsimp [k]; omega⟩
    · intro j hj
      rfl
  unfold highObservedCost
  push_cast
  rw [hBij, mul_sum]
  have hs (k : ℕ) :
      ((min (fourRank n) (highSlotLayer n p hp ((k : ℤ)+1)) : ℕ) : ℝ) ≤
      (n : ℝ)*min 70 (highBoxLayerRate ((k : ℤ)+1) ((p:ℝ)/n))+105 := by
    have hL := highSlotLayer_le_boxLayerRate n p hp hn hpL ((k : ℤ)+1) (by omega)
    rw [Nat.cast_min, fourRank, Nat.cast_mul, Nat.cast_ofNat, mul_min_of_nonneg _ _ hN]
    by_cases h : (70 : ℝ) ≤ highBoxLayerRate ((k : ℤ)+1) ((p:ℝ)/n)
    · rw [min_eq_left (mul_le_mul_of_nonneg_left h hN)]
      linarith only [min_le_left ((70:ℝ)*n) (highSlotLayer n p hp ((k : ℤ)+1) : ℝ)]
    · rw [min_eq_right (mul_le_mul_of_nonneg_left (le_of_not_ge h) hN)]
      exact (min_le_right _ _).trans hL
  calc
    _ ≤ ∑ k ∈ range 14, ((n : ℝ)*min 70 (highBoxLayerRate ((k : ℤ)+1) ((p:ℝ)/n))+105) :=
      sum_le_sum (fun k _ => by simpa only [Nat.cast_min] using hs k)
    _ = _ := by norm_num [sum_add_distrib]

theorem signedPrimeExponent_le_frozen_highRow (n p : ℕ) [Fact p.Prime]
    (hn : 0 < n) (hL : 46*n < p) (r : HighRow) (hr : r ∈ highRows)
    (hP : (p : ℝ)/(n : ℝ) ∈ Set.Icc (endpoint r.a) (endpoint r.b)) :
    signedPrimeExponent n p ≤ (n : ℝ) *
      (highRowRate r ((p:ℝ)/(n:ℝ)) + factorialTailWeight ((p:ℝ)/(n:ℝ)))+1470 := by
  have hp : p.Prime := Fact.out
  have hs := signedPrimeExponent_le_highObserved n p hn hL
  have ho := highObservedCost_le_row n p hp.pos hn hL r hr hP
  linarith [mul_add (n:ℝ) (highRowRate r ((p:ℝ)/n)) (factorialTailWeight ((p:ℝ)/n))]

/-- The half-open partition also gives a pointwise bound when the frequency
is exactly a shared room endpoint. -/
theorem highWindow_bound_all (n p : ℕ) [Fact p.Prime] (hn : 0 < n)
    (hL : 46*n < p) (hU : p ≤ 54*n) :
    ∃ r ∈ highRows, (p : ℝ)/(n : ℝ) ∈ Set.Ioc (endpoint r.a) (endpoint r.b) ∧
      signedPrimeExponent n p ≤ (n : ℝ) *
        (highRowRate r ((p:ℝ)/(n:ℝ)) + factorialTailWeight ((p:ℝ)/(n:ℝ)))+1470 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hl : (46:ℝ) < (p:ℝ)/(n:ℝ) := by
    apply (lt_div_iff₀ hn').mpr
    exact_mod_cast hL
  have hu : (p:ℝ)/(n:ℝ) ≤ 54 := by
    apply (div_le_iff₀ hn').mpr
    exact_mod_cast hU
  obtain ⟨r,hr,ha,hb⟩ := highSiteBand_cover hl hu
  exact ⟨r,hr,⟨ha,hb⟩,signedPrimeExponent_le_frozen_highRow n p hn hL r hr ⟨ha.le,hb⟩⟩

/-- The nine open high-prime rooms bound the actual signed prime exponent. -/
theorem highWindowPointwise_actual : HighWindowPointwise 1470 := by
  intro r hr
  filter_upwards [Filter.eventually_gt_atTop (0 : ℕ)] with n hn
  intro p hp hP
  let _ : Fact p.Prime := ⟨hp⟩
  have h := List.all_eq_true.mp highTail_checked.1 r hr
  unfold checkHighRow at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hda : 0 < (r.a.den : ℝ) := by
    exact_mod_cast (validInterval_sound h.1.1.1.1.1).1
  have ha : (46:ℝ) ≤ endpoint r.a := by
    unfold endpoint
    apply (le_div_iff₀ hda).mpr
    exact_mod_cast h.1.1.1.1.2
  have hL : 46*n < p := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    exact_mod_cast (lt_div_iff₀ hn').mp (ha.trans_lt hP.1)
  exact signedPrimeExponent_le_frozen_highRow n p hn hL r hr ⟨hP.1.le,hP.2.le⟩

end OddZetaFour.G46.Arithmetic

