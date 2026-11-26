import OddZetaFour.G46.Arithmetic.HighObservedCost

/-! Integer boxes for high-prime radii and the 14-layer capacity bound. -/

noncomputable section

open Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

def highPoleLo : Fin 7 → ℕ := ![0,16,17,18,19,20,21]
def highPoleHi : Fin 7 → ℕ := ![16,17,18,19,20,21,23]
def highPoleSize : Fin 7 → ℕ := ![10,9,8,7,6,5,4]

def highZeroLo : Fin 3 → ℕ := ![23,29,30]
def highZeroHi : Fin 3 → ℕ := ![29,30,31]

def highPoleClass (n r : ℕ) : Fin 7 :=
  if r ≤ 16*n then 0 else if r ≤ 17*n then 1 else if r ≤ 18*n then 2 else
  if r ≤ 19*n then 3 else if r ≤ 20*n then 4 else if r ≤ 21*n then 5 else 6

def highZeroClass (n p r : ℕ) : Fin 3 :=
  if p-r ≤ 29*n then 0 else if p-r ≤ 30*n then 1 else 2

theorem highPoleClass_spec (n r : ℕ) (hr : r ≤ 23*n) :
    let i := highPoleClass n r
    highPoleLo i*n ≤ r ∧ r ≤ highPoleHi i*n ∧
      poleOrder n (center n-r) = highPoleSize i := by
  have hm : poleOrder n (center n-r) = (if r ≤ 23*n then (1 : ℕ) else 0) + ((if r ≤ 23*n then (1 : ℕ) else 0) + ((if r ≤ 23*n then (1 : ℕ) else 0) + ((if r ≤ 23*n then (1 : ℕ) else 0) + ((if r ≤ 21*n then (1 : ℕ) else 0) + ((if r ≤ 20*n then (1 : ℕ) else 0) + ((if r ≤ 19*n then (1 : ℕ) else 0) + ((if r ≤ 18*n then (1 : ℕ) else 0) + ((if r ≤ 17*n then (1 : ℕ) else 0) + ((if r ≤ 16*n then (1 : ℕ) else 0)))))))))) := by
    rw [Padic.poleOrder_center_sub n r (by unfold center; omega)]
    simp only [Padic.poleMultiplicity, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  simp only [highPoleClass]
  split_ifs
  all_goals rw [hm]
  all_goals
    rw [ite_eq_left hr]
    first
    | rw [ite_eq_left (show r ≤ 21*n by omega)]
    | rw [ite_eq_right (show ¬r ≤ 21*n by omega)]
    first
    | rw [ite_eq_left (show r ≤ 20*n by omega)]
    | rw [ite_eq_right (show ¬r ≤ 20*n by omega)]
    first
    | rw [ite_eq_left (show r ≤ 19*n by omega)]
    | rw [ite_eq_right (show ¬r ≤ 19*n by omega)]
    first
    | rw [ite_eq_left (show r ≤ 18*n by omega)]
    | rw [ite_eq_right (show ¬r ≤ 18*n by omega)]
    first
    | rw [ite_eq_left (show r ≤ 17*n by omega)]
    | rw [ite_eq_right (show ¬r ≤ 17*n by omega)]
    first
    | rw [ite_eq_left (show r ≤ 16*n by omega)]
    | rw [ite_eq_right (show ¬r ≤ 16*n by omega)]
    first
    | change 0*n ≤ r ∧ r ≤ 16*n ∧ _ = 10
      omega
    | change 16*n ≤ r ∧ r ≤ 17*n ∧ _ = 9
      omega
    | change 17*n ≤ r ∧ r ≤ 18*n ∧ _ = 8
      omega
    | change 18*n ≤ r ∧ r ≤ 19*n ∧ _ = 7
      omega
    | change 19*n ≤ r ∧ r ≤ 20*n ∧ _ = 6
      omega
    | change 20*n ≤ r ∧ r ≤ 21*n ∧ _ = 5
      omega
    | change 21*n ≤ r ∧ r ≤ 23*n ∧ _ = 4
      omega

theorem highZeroClass_spec (n p r : ℕ) (hpL : 46*n < p)
    (hr : r ≤ 23*n) (hres : p ≤ 31*n+r) :
    let j := highZeroClass n p r
    highZeroLo j*n ≤ p-r ∧ p-r ≤ highZeroHi j*n := by
  simp only [highZeroClass]
  split_ifs
  · change 23*n ≤ p-r ∧ p-r ≤ 29*n
    omega
  · change 29*n ≤ p-r ∧ p-r ≤ 30*n
    omega
  · change 30*n ≤ p-r ∧ p-r ≤ 31*n
    omega

private theorem right_eval_count_ge_one_of_radius (n p r : ℕ)
    (hr : r ≤ 23*n) (b : Fin 5) (hblo : (41-(zeroEnd b : ℤ))*n < (p-r : ℕ))
    (hbhi : (p-r : ℕ) ≤ (41-zeroStart b)*n) (hrp : r ≤ p) :
    1 ≤ cutZeroCount (range (zeroLength b*n))
      (rightFactorConstant n b (-(p : ℤ)-(center n-r : ℕ))) := by
  let t : ℤ := -(p : ℤ)-(center n-r : ℕ)
  let i : ℤ := (p-r : ℕ)-((41-(zeroEnd b : ℤ))*n+1)
  have hi0 : 0 ≤ i := by unfold i; omega
  have hic : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi0
  have hbe : (zeroLength b : ℤ) = (zeroEnd b : ℤ)-zeroStart b := by
    fin_cases b <;> decide +kernel
  have hr' : r ≤ center n := by unfold center; omega
  have hpcast : ((p-r : ℕ) : ℤ) = (p : ℤ)-(r : ℤ) := Nat.cast_sub hrp
  have hrcast : ((center n-r : ℕ) : ℤ) = (center n : ℤ)-(r : ℤ) := Nat.cast_sub hr'
  have hcen : (center n : ℤ) = 41*(n : ℤ)+1 := by simp [center]
  have him : i.toNat < zeroLength b*n := by
    have hh : (i.toNat : ℤ) < ((zeroLength b*n : ℕ) : ℤ) := by
      rw [hic, Nat.cast_mul,hbe]
      unfold i
      nlinarith only [hbhi]
    exact_mod_cast hh
  have hiEval : rightFactorConstant n b t i.toNat = 0 := by
    unfold rightFactorConstant rightStartAddress t
    rw [hic, hrcast, hcen]
    unfold i
    rw [hpcast]
    ring
  exact Finset.card_pos.mpr ⟨i.toNat, mem_filter.mpr ⟨mem_range.mpr him,hiEval⟩⟩

theorem kernelEvalZeroCount_le_aliasCount (n p : ℕ) (t : ℤ) :
    kernelEvalZeroCount n t ≤ numeratorAliasCount n p t := by
  unfold kernelEvalZeroCount numeratorAliasCount
  apply sum_le_sum
  intro b _
  apply add_le_add <;>
    apply card_le_card <;> intro j hj <;>
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2 ▸ dvd_zero _⟩

theorem highZeroClass_le_eval_count (n p r : ℕ) (hpL : 46*n < p)
    (hr : r ≤ 23*n) (hres : p ≤ 31*n+r) :
    (highZeroClass n p r).val ≤ kernelEvalZeroCount n (-(p : ℤ)-(center n-r : ℕ)) := by
  let t : ℤ := -(p : ℤ)-(center n-r : ℕ)
  let e := kernelEvalZeroCount n t
  have he (b : Fin 5) :
      cutZeroCount (range (zeroLength b*n)) (rightFactorConstant n b t) ≤ e := by
    unfold e kernelEvalZeroCount
    refine (Nat.le_add_left _ _).trans (single_le_sum (s := univ) (f := fun b =>
      cutZeroCount (range (zeroLength b*n)) (leftFactorConstant n b t) +
      cutZeroCount (range (zeroLength b*n)) (rightFactorConstant n b t))
      (fun _ _ => Nat.zero_le _) (mem_univ b))
  have hsum :
      cutZeroCount (range (zeroLength (3 : Fin 5)*n)) (rightFactorConstant n 3 t) +
      cutZeroCount (range (zeroLength (4 : Fin 5)*n)) (rightFactorConstant n 4 t) ≤ e := by
    let left := fun b : Fin 5 => cutZeroCount (range (zeroLength b*n)) (leftFactorConstant n b t)
    let right := fun b : Fin 5 => cutZeroCount (range (zeroLength b*n)) (rightFactorConstant n b t)
    have hsub : ({(3:Fin 5),4}:Finset (Fin 5)) ⊆ univ := subset_univ _
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun b => left b+right b)
      hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_insert (by decide : (3:Fin 5) ∉ ({4}:Finset (Fin 5))), Finset.sum_singleton] at hh
    exact (show right 3 + right 4 ≤ (left 3+right 3)+(left 4+right 4) by omega).trans hh
  have h29 (h : ¬p-r ≤ 29*n) :
      1 ≤ cutZeroCount (range (zeroLength (4 : Fin 5)*n)) (rightFactorConstant n 4 t) := by
    apply right_eval_count_ge_one_of_radius n p r hr (4 : Fin 5)
    · change (29:ℤ)*(n:ℤ) < ((p-r:ℕ):ℤ)
      exact_mod_cast (show 29*n < p-r by omega)
    · change ((p-r:ℕ):ℤ) ≤ (45:ℤ)*(n:ℤ)
      exact_mod_cast (show p-r ≤ 45*n by omega)
    · omega
  have h30 (h : ¬p-r ≤ 30*n) :
      1 ≤ cutZeroCount (range (zeroLength (3 : Fin 5)*n)) (rightFactorConstant n 3 t) := by
    apply right_eval_count_ge_one_of_radius n p r hr (3 : Fin 5)
    · change (30:ℤ)*(n:ℤ) < ((p-r:ℕ):ℤ)
      exact_mod_cast (show 30*n < p-r by omega)
    · change ((p-r:ℕ):ℤ) ≤ (44:ℤ)*(n:ℤ)
      exact_mod_cast (show p-r ≤ 44*n by omega)
    · omega
  change (highZeroClass n p r).val ≤ e
  unfold highZeroClass
  split_ifs with h h'
  · simp
  · have := h29 h
    have := he 4
    omega
  · have := h29 h
    have := h30 h'
    omega

def highBoxSlots (m z : ℕ) (j : ℤ) : ℕ :=
  min (min m (5-z)) (1+((m : ℤ)+4-z-j)/2).toNat

def highBoxRadii (n p : ℕ) (i : Fin 7) (z : Fin 3) : Finset ℕ :=
  Icc (max (highPoleLo i*n) (p-highZeroHi z*n)) (min (highPoleHi i*n) (p-highZeroLo z*n))

def highBoxGrid (n p : ℕ) (j : ℤ) : Finset (Σ _ : Fin 7 × Fin 3, ℕ × ℕ) :=
  univ.sigma fun iz : Fin 7 × Fin 3 =>
    (highBoxRadii n p iz.1 iz.2) ×ˢ range (highBoxSlots (highPoleSize iz.1) iz.2.val j)

/-- A selected actual slot injects into its radius/zero box in the upper grid. -/
theorem highSlotLayer_le_boxGrid (n p : ℕ) (hp : 0 < p) (hpL : 46*n < p)
    (j : ℤ) (hj : 0 < j) :
    highSlotLayer n p hp j ≤ (highBoxGrid n p j).card := by
  classical
  unfold highSlotLayer
  let f : FoldedSlot n p hp → Σ _ : Fin 7 × Fin 3, ℕ × ℕ := fun u =>
    ⟨(highPoleClass n u.1.val, highZeroClass n p u.1.val),(u.1.val,u.2.val)⟩
  apply Finset.card_le_card_of_injOn f
  · intro u hu
    have hc : j ≤ highSlotCost n p hp u := (mem_filter.mp hu).2
    have hr : u.1.val ≤ 23*n := by
      by_contra! h
      have hz := fiberDegree_high_of_large_radius n p hp hpL u.1 h
      have ha := u.2.isLt
      omega
    by_cases hres : 0 < u.1.val ∧ p ≤ 31*n+u.1.val
    · let r := u.1.val
      let a := u.2.val
      let k := center n-r
      let t : ℤ := -(p : ℤ)-k
      let i := highPoleClass n r
      let z := highZeroClass n p r
      have hz := highZeroClass_le_eval_count n p r hpL hr hres.2
      have hza := kernelEvalZeroCount_le_aliasCount n p t
      obtain ⟨hrl,hru,hm⟩ := highPoleClass_spec n r hr
      obtain ⟨hzl,hzu⟩ := highZeroClass_spec n p r hpL hr hres.2
      have hal : a < highPoleSize i := by
        exact u.2.isLt.trans_le ((fiberDegree_high n p hp hpL u.1 hr).le.trans hm.le)
      have hc' : j ≤ -truncatedIsolatedSlot (poleOrder n k) (kernelEvalZeroCount n t) a 0
          (numeratorAliasCount n p t : ℤ) := by simpa [highSlotCost,hres,r,a,k,t] using hc
      have hcut : a < 5-kernelEvalZeroCount n t := by
        unfold truncatedIsolatedSlot at hc'
        split_ifs at hc' with hcut
        · exact hcut
        · omega
      have hdiag : j ≤ (highPoleSize i : ℤ)+4-z.val-2*(a : ℤ) := by
        rw [show poleOrder n k = highPoleSize i from hm] at hc'
        rw [truncatedIsolatedSlot, if_pos hcut] at hc'
        change z.val ≤ kernelEvalZeroCount n t at hz
        omega
      have hs : a < highBoxSlots (highPoleSize i) z.val j := by
        unfold highBoxSlots
        change z.val ≤ kernelEvalZeroCount n t at hz
        omega
      have hrl' : highPoleLo i*n ≤ r := hrl
      have hru' : r ≤ highPoleHi i*n := hru
      have hzl' : highZeroLo z*n ≤ p-r := hzl
      have hzu' : p-r ≤ highZeroHi z*n := hzu
      have hrp : r ≤ p := by dsimp [r]; omega
      have hlo : p-highZeroHi z*n ≤ r := by omega
      have hhi : r ≤ p-highZeroLo z*n := by omega
      have hmem : r ∈ highBoxRadii n p i z :=
        mem_Icc.mpr ⟨max_le hrl' hlo, le_min hru' hhi⟩
      change ⟨(i,z),(r,a)⟩ ∈ highBoxGrid n p j
      exact mem_sigma.mpr ⟨mem_univ _, mem_product.mpr ⟨hmem, mem_range.mpr hs⟩⟩
    · simp [highSlotCost,hres] at hc
      omega
  · intro u hu v hv huv
    have hpairs : (u.1.val,u.2.val) = (v.1.val,v.2.val) :=
      congrArg (fun x : Σ _ : Fin 7 × Fin 3, ℕ × ℕ => x.2) huv
    have hr : u.1 = v.1 := Fin.ext (congrArg Prod.fst hpairs)
    rcases u with ⟨ru,au⟩
    rcases v with ⟨rv,av⟩
    dsimp at hr
    subst rv
    have ha : au = av := Fin.ext (congrArg Prod.snd hpairs)
    subst av
    rfl

def highBoxWidth (i : Fin 7) (z : Fin 3) (P : ℝ) : ℝ :=
  max 0 (min (highPoleHi i : ℝ) (P-highZeroLo z) -
    max (highPoleLo i : ℝ) (P-highZeroHi z))

def highBoxLayerRate (j : ℤ) (P : ℝ) : ℝ :=
  ∑ iz : Fin 7 × Fin 3, highBoxWidth iz.1 iz.2 P *
    highBoxSlots (highPoleSize iz.1) iz.2.val j

private theorem highBoxRadii_card_le (n p : ℕ) (hn : 0 < n) (hpL : 46*n < p)
    (i : Fin 7) (z : Fin 3) :
    ((highBoxRadii n p i z).card : ℝ) ≤
      (n : ℝ)*highBoxWidth i z ((p : ℝ)/n)+1 := by
  have hR : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : highZeroLo z*n ≤ p := by fin_cases z <;> norm_num [highZeroLo] <;> omega
  have hh : highZeroHi z*n ≤ p := by fin_cases z <;> norm_num [highZeroHi] <;> omega
  let L := max (highPoleLo i*n) (p-highZeroHi z*n)
  let U := min (highPoleHi i*n) (p-highZeroLo z*n)
  have hL : (L : ℝ) = (n : ℝ)*max (highPoleLo i : ℝ) ((p : ℝ)/n-highZeroHi z) := by
    unfold L
    rw [Nat.cast_max, Nat.cast_sub hh, Nat.cast_mul, Nat.cast_mul, mul_max_of_nonneg _ _ hR.le]
    have he : (p : ℝ) - (highZeroHi z : ℝ)*n = n*((p : ℝ)/n-highZeroHi z) := by
      field_simp [hR.ne']
    rw [he, mul_comm (highPoleLo i : ℝ)]
  have hU : (U : ℝ) = (n : ℝ)*min (highPoleHi i : ℝ) ((p : ℝ)/n-highZeroLo z) := by
    unfold U
    rw [Nat.cast_min, Nat.cast_sub hl, Nat.cast_mul, Nat.cast_mul, mul_min_of_nonneg _ _ hR.le]
    have he : (p : ℝ) - (highZeroLo z : ℝ)*n = n*((p : ℝ)/n-highZeroLo z) := by
      field_simp [hR.ne']
    rw [he, mul_comm (highPoleHi i : ℝ)]
  change ((Icc L U).card : ℝ) ≤ _
  rw [Nat.card_Icc, highBoxWidth, mul_max_of_nonneg _ _ hR.le, mul_zero, mul_sub, ← hL, ← hU]
  by_cases hLU : L ≤ U + 1
  · rw [Nat.cast_sub hLU, Nat.cast_add, Nat.cast_one]
    linarith only [le_max_right 0 ((U : ℝ)-L)]
  · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
    linarith only [le_max_left 0 ((U : ℝ)-L)]

theorem highSlotLayer_le_boxLayerRate (n p : ℕ) (hp : 0 < p) (hn : 0 < n)
    (hpL : 46*n < p) (j : ℤ) (hj : 0 < j) :
    (highSlotLayer n p hp j : ℝ) ≤
      (n : ℝ)*highBoxLayerRate j ((p : ℝ)/n)+105 := by
  have h := highSlotLayer_le_boxGrid n p hp hpL j hj
  have hcap (iz : Fin 7 × Fin 3) : highBoxSlots (highPoleSize iz.1) iz.2.val j ≤ 5 := by
    unfold highBoxSlots
    omega
  calc
    _ ≤ ((highBoxGrid n p j).card : ℝ) := by exact_mod_cast h
    _ = ∑ iz : Fin 7 × Fin 3, ((highBoxRadii n p iz.1 iz.2).card : ℝ) *
        highBoxSlots (highPoleSize iz.1) iz.2.val j := by
      unfold highBoxGrid
      rw [card_sigma, Nat.cast_sum]
      simp only [card_product, card_range, Nat.cast_mul]
    _ ≤ ∑ iz : Fin 7 × Fin 3, ((n : ℝ)*highBoxWidth iz.1 iz.2 ((p : ℝ)/n)+1) *
        highBoxSlots (highPoleSize iz.1) iz.2.val j :=
      sum_le_sum (fun iz _ => mul_le_mul_of_nonneg_right
        (highBoxRadii_card_le n p hn hpL iz.1 iz.2) (by positivity))
    _ ≤ (n : ℝ)*highBoxLayerRate j ((p : ℝ)/n)+105 := by
      simp only [add_mul, one_mul, sum_add_distrib, mul_assoc, ← mul_sum, highBoxLayerRate]
      apply add_le_add_right
      calc
        _ ≤ ∑ _ : Fin 7 × Fin 3, (5 : ℝ) := sum_le_sum (fun iz _ => by exact_mod_cast hcap iz)
        _ = 105 := by norm_num

end OddZetaFour.G46.Arithmetic

