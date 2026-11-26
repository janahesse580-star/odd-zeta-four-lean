import OddZetaFour.G46.Arithmetic.ShortPenaltyBudget
import OddZetaFour.G46.Arithmetic.ShortStripConstancy
import OddZetaFour.G46.Arithmetic.RadiusWallSet

/-! Identify the frozen integer penalty with the actual slot estimates off
the folded walls. At an isolated pole the certified zero count is only a
lower bound, which is sufficient for the direction of the penalty bound. -/

noncomputable section

open Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

open private poleMultiplicity_formula from OddZetaFour.G46.Padic.Zones

private theorem short_pos_endpoint_in_signed (e : ℤ) (h : e ∈ Certificate.endpoints) :
    e ∈ signedRoomWalls ∧ -e ∈ signedRoomWalls := by
  unfold signedRoomWalls
  constructor
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,h,rfl⟩))

private theorem short_signed_neg_closed (e : ℤ) (h : e ∈ signedRoomWalls) :
    -e ∈ signedRoomWalls := by
  unfold signedRoomWalls at h
  simp only [List.cons_append,List.mem_cons,List.mem_append,List.mem_map] at h
  rcases h with rfl | h | ⟨y,hy,rfl⟩
  · simp [signedRoomWalls]
  · exact (short_pos_endpoint_in_signed _ h).2
  · simpa only [neg_neg] using (short_pos_endpoint_in_signed _ hy).1

theorem short_no_signed_wall_congruence (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1))
    (hr : r ∉ shortGridWallClasses p n) {e : ℤ} (he : e ∈ signedRoomWalls) :
    ¬e*n ≡ (r.val : ℤ) [ZMOD (p : ℤ)] := by
  intro h
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp h
  have hs : (4:ℤ)*r.val = e*(4*n)+j*(4*p) := by nlinarith only [hj]
  have hm := short_wall_of_shift (4*p) (4*n) (4*(r.val:ℤ)) e j
    (by exact_mod_cast (show 0 < 4*p by omega))
    (by positivity) (by have := r.isLt; omega) he hs
  exact hr (mem_filter.mpr ⟨mem_univ _,hm⟩)

private theorem short_off_radiusWall (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1))
    (hr : r ∉ shortGridWallClasses p n) :
    r ∉ radiusWallSet n p hp := by
  intro h
  obtain ⟨e,he,her⟩ := mem_image.mp h
  have he' := List.mem_toFinset.mp he
  have hdvd := foldMod_congruence p hp (e*n)
  rw [her] at hdvd
  have hc := (Int.modEq_iff_dvd.mpr hdvd).symm
  unfold foldSign at hc
  split_ifs at hc
  · exact short_no_signed_wall_congruence n p hp r hr he'
      (by simpa only [one_mul] using hc)
  · exact short_no_signed_wall_congruence n p hp r hr (short_signed_neg_closed e he')
      (by simpa only [neg_one_mul,neg_mul,one_mul] using hc)

private theorem short_certificate_multiplicity (n s : ℕ)
    (h : ∀ e ∈ Certificate.endpoints, (s:ℤ) ≠ e*n) :
    Certificate.multiplicity s n = (Padic.poleMultiplicity n s : ℤ) := by
  have ht (k : ℕ) (hk : (k : ℤ) ∈ Certificate.endpoints) :
      ((s : ℤ) < (k : ℤ)*n) ↔ s ≤ k*n := by
    have hne := h k hk
    rw [← Nat.cast_mul, Nat.cast_lt]
    have he : s ≠ k*n := by
      intro H
      exact hne (by exact_mod_cast H)
    omega
  have h16 : (s:ℤ) < 16*(n:ℤ) ↔ s ≤ 16*n := ht 16 (by decide)
  have h17 : (s:ℤ) < 17*(n:ℤ) ↔ s ≤ 17*n := ht 17 (by decide)
  have h18 : (s:ℤ) < 18*(n:ℤ) ↔ s ≤ 18*n := ht 18 (by decide)
  have h19 : (s:ℤ) < 19*(n:ℤ) ↔ s ≤ 19*n := ht 19 (by decide)
  have h20 : (s:ℤ) < 20*(n:ℤ) ↔ s ≤ 20*n := ht 20 (by decide)
  have h21 : (s:ℤ) < 21*(n:ℤ) ↔ s ≤ 21*n := ht 21 (by decide)
  have h23 : (s:ℤ) < 23*(n:ℤ) ↔ s ≤ 23*n := ht 23 (by decide)
  rw [poleMultiplicity_formula]
  simp only [Certificate.multiplicity, Certificate.radii, List.foldl_cons,List.foldl_nil,
    h16,h17,h18,h19,h20,h21,h23]
  have step (c : Prop) [Decidable c] (a m : ℤ) :
      (if c then a+m else a) = a+(if c then m else 0) := by
    split_ifs <;> simp
  have wt (c : Prop) [Decidable c] :
      (if c then (4:ℤ) else 0) = 4*(if c then 1 else 0) := by
    split_ifs <;> norm_num
  simp only [step, wt, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    apply_ite (fun z : ℕ => (z:ℤ)), Nat.cast_zero, Nat.cast_one]
  ring

private theorem short_multiplicity_eq_zero_iff (n s : ℕ)
    (h : ∀ e ∈ Certificate.endpoints, (s:ℤ) ≠ e*n) :
    Certificate.multiplicity s n = 0 ↔ 23*n < s := by
  rw [short_certificate_multiplicity n s h, Int.natCast_eq_zero]
  constructor
  · intro hz
    by_contra! hl
    have h0 : s ≤ Padic.poleRadius n 0 := by
      simpa [Padic.poleRadius,offsets] using hl
    have hsum := single_le_sum (f := fun b : Fin 10 =>
      if s ≤ Padic.poleRadius n b then (1:ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ (0:Fin 10))
    change (if s ≤ Padic.poleRadius n 0 then (1:ℕ) else 0) ≤ Padic.poleMultiplicity n s at hsum
    rw [ite_eq_left h0,hz] at hsum
    omega
  · intro hs
    unfold Padic.poleMultiplicity
    apply sum_eq_zero
    intro b _
    have hb : Padic.poleRadius n b ≤ 23*n := Nat.mul_le_mul_right n (Nat.sub_le _ _)
    exact ite_eq_right (by omega)

open private baseScore radii zeros from OddZetaFour.G46.Certificate.FastMiddle

theorem shortNormalization_eq_certificate (n p : ℕ) [Fact p.Prime] (hp2 : 2 < p)
    (hsq : 46*n < p^2) :
    padicValRat p (normalization n) =
      Certificate.radii.foldl (fun s (v,m) => s+m*(2*v*n/p)) 0 -
      Certificate.zeroBands.foldl (fun s (a,b) => s+2*((b-a)*n/p)) 0 := by
  rw [normalization_eq_middleBaseScore n p hp2 hsq]
  norm_num [baseScore, radii, zeros, Certificate.radii, Certificate.zeroBands]
  ring

private theorem shortPenalty_foldl_sum (L : List ℕ) (f : ℕ → ℤ) (s : ℤ) :
    L.foldl (fun t a => t+f a) s = s+(L.map f).sum := by
  induction L generalizing s with
  | nil => simp
  | cons a L ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

private theorem shortPenalty_range_eq_sum (m : ℕ) (f : ℕ → ℤ) :
    (List.range m).foldl (fun t a => t+f a) 0 = ∑ a : Fin m, f a := by
  rw [shortPenalty_foldl_sum,zero_add,Fin.sum_univ_eq_sum_range]
  exact (List.sum_toFinset _ List.nodup_range).symm.trans (by rw [List.toFinset_range])

private theorem shortIntegerPenalty_eq_for_nonzero (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1))
    (hr : r.val ≠ 0) (q : ℕ) (cutoff : ℤ) (f : ℕ → ℤ) :
    shortIntegerPenalty n p hp r q cutoff f =
      ∑ a : Fin (fiberDegree n p hp r), max 0 (cutoff-f a+2*((min a.val q : ℕ) : ℤ)) := by
  simp only [shortIntegerPenalty,evenFoldSlotDegree,hr,ite_false]

theorem shortActualPenalty_le_certificate_of_off_walls
    (n p : ℕ) [Fact p.Prime] (hp : 0 < p) (hp2 : 2 < p)
    (hp25 : 25*n < p) (hp46 : p ≤ 46*n) (hsq : 46*n < p^2) (hodd : Odd p)
    (r : Fin (p/2+1)) (hoff : r ∉ shortGridWallClasses p n)
    (q : ℕ) (cutoff : ℤ) (split : Bool) (h31 : split = true → 31*n < p) :
    shortActualPenalty n p hp r q cutoff split ≤ Certificate.shortPenalty r.val p n q cutoff split := by
  let β := padicValRat p (normalization n)
  let m := fiberDegree n p hp r
  let z := centeredZeroAliases n p r.val
  let m1 := Certificate.multiplicity r.val n
  let m2 := Certificate.multiplicity ((p:ℤ)-r.val) n
  let e := Certificate.evalZeros ((p:ℤ)-r.val) n
  let cost (slot : ℤ) (a : ℕ) := max 0 (cutoff-slot+2*((min a q : ℕ):ℤ))
  have hr0 : r.val ≠ 0 := by
    intro h
    apply hoff
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [h,Nat.cast_zero,mul_zero]
    exact List.mem_cons_self
  have hrle : r.val ≤ p := by have := r.isLt; omega
  have hEq1 (u : ℤ) (hu : u ∈ Certificate.endpoints) : (r.val:ℤ) ≠ u*n := by
    intro h
    apply short_no_signed_wall_congruence n p hp r hoff (short_pos_endpoint_in_signed _ hu).1
    rw [h]
  have hEq2 (u : ℤ) (hu : u ∈ Certificate.endpoints) : ((p-r.val : ℕ):ℤ) ≠ u*n := by
    intro h
    apply short_no_signed_wall_congruence n p hp r hoff (short_pos_endpoint_in_signed _ hu).2
    apply Int.modEq_iff_dvd.mpr
    refine ⟨1,?_⟩
    rw [Nat.cast_sub hrle] at h
    linarith only [h]
  have hm2 : m2 = 0 ↔ 23*n < p-r.val := by
    unfold m2
    rw [← Nat.cast_sub hrle]
    exact short_multiplicity_eq_zero_iff n _ hEq2
  have hm : (m:ℤ) = m1+m2 := by
    unfold m1 m2
    rw [short_certificate_multiplicity n _ hEq1, ← Nat.cast_sub hrle,
      short_certificate_multiplicity n _ hEq2]
    unfold m
    rw [short_fiberDegree_eq n p hp (by omega) hodd r]
    have hs (u : ℕ) : (if u ≤ 23*n then poleOrder n (center n-u) else 0) =
        Padic.poleMultiplicity n u := by
      split_ifs with hu
      · exact Padic.poleOrder_center_sub n u (by unfold center; omega)
      · have hh : ∀ b : Fin 10, ¬u ≤ Padic.poleRadius n b := by
          intro b
          have h := Nat.mul_le_mul_right n (Nat.sub_le 23 (offsets b))
          unfold Padic.poleRadius
          omega
        simp only [Padic.poleMultiplicity,hh,ite_false,Finset.sum_const_zero]
    rw [hs,hs,Nat.cast_add]
  have hz := off_radiusWall_zero_count (short_off_radiusWall n p hp r hoff)
  have hreg' : (31*(n:ℤ)+r.val)/(p:ℤ) = 0 ↔ shortRegular n p r := by
    rw [Int.ediv_eq_iff_of_pos (by exact_mod_cast hp)]
    unfold shortRegular
    simp only [zero_mul,zero_add,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    omega
  have hreg : (m2 == 0 && ((31*(n:ℤ)+r.val)/(p:ℤ) == 0)) =
      decide (shortRegular n p r) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,hm2,hreg']
    exact ⟨And.right,fun h => ⟨by unfold shortRegular at h; omega,h⟩⟩
  have hsizes (f : ℕ → ℤ) :
      (List.range (m1+m2).toNat).foldl (fun s a => s+cost (f a) a) 0 =
        ∑ a : Fin m, cost (f a) a := by
    rw [←hm,Int.toNat_natCast]
    exact shortPenalty_range_eq_sum m _
  unfold Certificate.shortPenalty
  dsimp only
  change shortActualPenalty n p hp r q cutoff split ≤ _
  rw [← shortNormalization_eq_certificate n p hp2 hsq, ← hz]
  change shortActualPenalty n p hp r q cutoff split ≤
    (if split && !(m2 == 0 && ((31*(n:ℤ)+r.val)/(p:ℤ) == 0)) && m2 == 0 then
       min ((List.range (m1+m2).toNat).foldl (fun s (a : ℕ) => s+cost
         (shortPlainFloor β z (m1+m2) (m2 == 0 && ((31*(n:ℤ)+r.val)/(p:ℤ) == 0)) a) a) 0)
         ((List.range (m1+m2).toNat).foldl (fun s (a : ℕ) => s+cost
           (if (a:ℤ) < max 0 (5-e) then min β (β+z-(m1+m2)-4+2*(a:ℤ)) else β) a) 0)
     else (List.range (m1+m2).toNat).foldl (fun s (a : ℕ) => s+cost
       (shortPlainFloor β z (m1+m2) (m2 == 0 && ((31*(n:ℤ)+r.val)/(p:ℤ) == 0)) a) a) 0)
  rw [hreg,hsizes,hsizes,←hm]
  unfold shortActualPenalty
  have hp' : shortIntegerPenalty n p hp r q cutoff (shortPlainSlot n p hp r) =
      ∑ a : Fin m, cost (shortPlainFloor β z m (decide (shortRegular n p r)) a.val) a.val := by
    rw [shortIntegerPenalty_eq_for_nonzero n p hp r hr0]
    rfl
  rw [hp']
  split_ifs with hsplit
  · apply le_min (min_le_left _ _)
    apply (min_le_right _ _).trans
    simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,beq_iff_eq,hm2] at hsplit
    have hr23 : r.val ≤ 23*n := by
      have hhalf := r.isLt
      omega
    have hcan : shortCanSplit n p r := ⟨Nat.pos_of_ne_zero hr0,hr23,hsplit.2,
      h31 hsplit.1.1,hsplit.1.2⟩
    rw [shortIntegerPenalty_eq_for_nonzero n p hp r hr0]
    apply Finset.sum_le_sum
    intro a _
    have hzer : e ≤ (kernelEvalZeroCount n (-(p:ℤ)-(center n-r.val:ℕ)) : ℤ) := by
      change Certificate.evalZeros ((p:ℤ)-r.val) n ≤ _
      rw [← Nat.cast_sub hrle]
      exact evalZeros_le_kernelEvalZeroCount n p r.val (by unfold center; omega) hrle
    have he : 0 ≤ e := by
      unfold e Certificate.evalZeros Certificate.zeroBands
      simp only [List.foldl_cons,List.foldl_nil]
      split_ifs <;> omega
    have he' : e.toNat ≤ kernelEvalZeroCount n (-(p:ℤ)-(center n-r.val:ℕ)) := by omega
    have hhead (a : ℕ) : ((a:ℤ) < max 0 (5-e)) ↔ a < 5-e.toNat := by omega
    have hmono := truncatedIsolatedSlot_mono_zeros m e.toNat
      (kernelEvalZeroCount n (-(p:ℤ)-(center n-r.val:ℕ))) a.val β z z he' le_rfl
    rw [shortAlternativeSlot, hsplit.1.1,decide_eq_true hcan]
    change cost (shortSplitSlot n p hp r a.val) a.val ≤ cost _ a.val
    have hs := max_le_max (le_refl (0:ℤ)) (show cutoff-shortSplitSlot n p hp r a.val+
        2*((min a.val q : ℕ):ℤ) ≤ cutoff-truncatedIsolatedSlot m e.toNat a.val β z+
        2*((min a.val q : ℕ):ℤ) by
      change cutoff-truncatedIsolatedSlot m
          (kernelEvalZeroCount n (-(p:ℤ)-(center n-r.val:ℕ))) a.val β z + _ ≤ _
      omega)
    simpa only [cost,truncatedIsolatedSlot,←hhead] using hs
  · exact min_le_left _ _

end OddZetaFour.G46.Arithmetic
