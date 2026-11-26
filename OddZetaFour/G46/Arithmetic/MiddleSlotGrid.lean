import OddZetaFour.G46.Arithmetic.FoldedDegreeBound
import OddZetaFour.G46.Arithmetic.MiddleBasisLayers
import OddZetaFour.G46.Arithmetic.OrdinaryFoldedCost
import OddZetaFour.G46.Arithmetic.MiddleSweepPenalty

/-! Integer penalties for the actual slots, including a uniform wall charge. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Certificate Finset OddZetaSix
open private baseScore from OddZetaFour.G46.Certificate.FastMiddle

def middleObservedPenalty (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1))
    (q : Option ℕ) (cutoff : ℕ) : ℤ :=
  let fold := q.getD (140*n/p)
  let C := diagonalClassCost n p (poleAliasMultiplicity n p r.val) (centeredZeroAliases n p r.val)
  ∑ a : Fin (fiberDegree n p hp r), max 0
    (C-2*((a.val:ℤ)-(min (evenFoldSlotDegree n p hp ⟨r,a⟩) fold : ℕ))-cutoff)

private theorem middleObservedPenalty_rat (n p : ℕ) (hp : 0 < p) (r : Fin (p/2+1))
    (q : Option ℕ) (cutoff : ℕ) :
    (middleObservedPenalty n p hp r q cutoff : ℚ) =
      ∑ a : Fin (fiberDegree n p hp r), max 0 (ordinaryFoldedSlotCost n p
        (q.getD (140*n/p)) hp (fun r => poleAliasMultiplicity n p r.val)
        (fun r => centeredZeroAliases n p r.val) ⟨r,a⟩-cutoff) := by
  unfold middleObservedPenalty ordinaryFoldedSlotCost
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro a _
  push_cast
  rfl

theorem signedPrimeExponent_le_middleObserved (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (hp2 : 2 < p) (hsq : 140*n < p^2) (q : Option ℕ) (cutoff : ℕ) :
    signedPrimeExponent n p ≤
      ((fourRank n : ℝ)*cutoff + middleFoldCharge p n q) +
        (∑ r : Fin (p/2+1), middleObservedPenalty n p hp r q cutoff : ℤ) := by
  let fold := q.getD (140*n/p)
  have hs := signedPrimeExponent_le_actualOrdinaryHistogram n p fold hp hp2 hsq (cutoff : ℚ)
    (by positivity)
  have hsum : (∑ j : FoldedSlot n p hp, max 0
      (ordinaryFoldedSlotCost n p fold hp
        (fun r => poleAliasMultiplicity n p r.val)
        (fun r => centeredZeroAliases n p r.val) j-cutoff)) =
      ((∑ r : Fin (p/2+1), middleObservedPenalty n p hp r q cutoff : ℤ) : ℚ) := by
    rw [Fintype.sum_sigma,Int.cast_sum]
    apply sum_congr rfl
    intro r _
    exact (middleObservedPenalty_rat n p hp r q cutoff).symm
  rw [hsum] at hs
  have hb : 2*(∑ i : Fin (fourRank n), max (0:ℚ) (((2*i.val/p : ℕ) : ℚ)-fold))
      ≤ (middleFoldCharge p n q : ℚ) := by
    have H := two_middleRowPenalty_le_charge p n hp q
    change 2*sixRowPenalty (fourRank n) p fold ≤ middleFoldCharge p n q at H
    unfold sixRowPenalty at H
    have het (i : Fin (fourRank n)) : max (0:ℚ) (((2*i.val/p : ℕ) : ℚ)-fold) =
        ((2*i.val/p-fold : ℕ) : ℚ) := by
      by_cases h : fold ≤ 2*i.val/p
      · rw [Nat.cast_sub h]
        exact max_eq_right (sub_nonneg.mpr (by exact_mod_cast h))
      · have hh : 2*i.val/p ≤ fold := le_of_not_ge h
        rw [Nat.sub_eq_zero_of_le hh, Nat.cast_zero]
        exact max_eq_left (sub_nonpos.mpr (by exact_mod_cast hh))
    simp_rw [het]
    rw [← Nat.cast_sum]
    exact_mod_cast H
  apply hs.trans
  push_cast
  have hbr : (2:ℝ)*(∑ i : Fin (fourRank n), max (0:ℝ)
      (((2*i.val/p : ℕ) : ℝ)-fold)) ≤ (middleFoldCharge p n q : ℝ) := by exact_mod_cast hb
  linarith only [hbr]

private theorem middleHits_le (lo hi x : ℤ) (p : ℕ) (hp : 0 < p) (B : ℤ)
    (h : hi-lo ≤ B*p) : hits lo hi x p ≤ B := by
  have hp' : (0:ℤ) < p := by exact_mod_cast hp
  have h' := Int.ediv_le_ediv hp' (show hi-x ≤ lo-x+B*p by omega)
  rw [Int.add_mul_ediv_right _ _ hp'.ne'] at h'
  unfold hits
  omega

theorem poleAliasMultiplicity_le_middle (n p : ℕ) (hp : 0 < p) (hP : n ≤ 2*p) (x : ℤ) :
    poleAliasMultiplicity n p x ≤ 940 := by
  rw [poleAliasMultiplicity_eq_hits n p hp]
  calc
    _ ≤ ∑ _ : Fin 10, (94 : ℤ) := by
      apply sum_le_sum
      intro b _
      have hR : Padic.poleRadius n b ≤ 23*n :=
        Nat.mul_le_mul_right n (Nat.sub_le 23 (offsets b))
      apply middleHits_le _ _ _ _ hp
      omega
    _ = _ := by simp

theorem middleNormalization_ge (n p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hsq : 46*n < p^2) (hP : n ≤ 2*p) :
    -320 ≤ padicValRat p (normalization n) := by
  rw [normalization_first_layer n p hp hsq]
  have hZ (b : Fin 5) : zeroLength b*n/p ≤ 32 := by
    have hh : zeroLength b ≤ 16 := by
      rw [Padic.zone_zeroLengths]
      fin_cases b <;> decide
    have hN : zeroLength b*n ≤ 32*p :=
      (Nat.mul_le_mul_right n hh).trans (by omega)
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < p)).2 (by omega))
  have hs : (∑ b : Fin 5, ((zeroLength b*n/p : ℕ) : ℤ)) ≤ 160 := by
    calc
      _ ≤ ∑ _ : Fin 5, (32 : ℤ) := sum_le_sum fun b _ => by exact_mod_cast hZ b
      _ = _ := by simp
  have hn : (0:ℤ) ≤ ∑ b : Fin 10, (((46-2*offsets b)*n/p : ℕ) : ℤ) :=
    sum_nonneg fun _ _ => Int.natCast_nonneg _
  linarith only [hs,hn]

theorem middleObservedPenalty_le_wall (n p : ℕ) [Fact p.Prime] (hp : 0 < p) (hp2 : 2 < p)
    (hsq : 46*n < p^2) (hP : n ≤ 2*p) (q : Option ℕ) (cutoff : ℕ) (r : Fin (p/2+1)) :
    middleObservedPenalty n p hp r q cutoff ≤ 2000000 := by
  have hc := fiberDegree_le_poleAliasMultiplicity n p hp r
  have hm := poleAliasMultiplicity_le_middle n p hp hP r.val
  have hb := middleNormalization_ge n p hp2 hsq hP
  have hz : 0 ≤ centeredZeroAliases n p r.val := Int.natCast_nonneg _
  have hd : diagonalClassCost n p (poleAliasMultiplicity n p r.val)
      (centeredZeroAliases n p r.val) ≤ 1264 := by
    unfold diagonalClassCost
    exact max_le (by decide) (by omega)
  have hk : 140*n/p ≤ 280 :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hp).2 (by omega))
  have hcut : (0 : ℤ) ≤ cutoff := Int.natCast_nonneg _
  calc
    _ ≤ ∑ _ : Fin (fiberDegree n p hp r), (1824:ℤ) := by
      unfold middleObservedPenalty evenFoldSlotDegree
      apply sum_le_sum
      intro a _
      apply max_le (by decide)
      split_ifs
      · have hK : ((min (140*n/p) (q.getD (140*n/p)) : ℕ) : ℤ) ≤ 280 := by
          exact_mod_cast (min_le_left (140*n/p) (q.getD (140*n/p))).trans hk
        have hA : (0:ℤ) ≤ a.val := Int.natCast_nonneg _
        linarith only [hd,hK,hcut,hA]
      · have hA : ((min a.val (q.getD (140*n/p)) : ℕ) : ℤ) ≤ (a.val:ℤ) := by
          exact_mod_cast min_le_left a.val (q.getD (140*n/p))
        linarith only [hd,hcut,hA]
    _ = (fiberDegree n p hp r : ℤ)*1824 := by simp
    _ ≤ _ := by linarith only [hc,hm]

private theorem middleSlotScore_cast (q : Option ℕ) (cutoff c i : ℕ) :
    ((middleSlotScore q c i-cutoff : ℕ) : ℤ) =
      max 0 ((c:ℤ)-2*((i-q.getD i : ℕ) : ℤ)-cutoff) := by
  have H (a b : ℕ) : ((a-b:ℕ):ℤ) = max 0 ((a:ℤ)-b) := by
    by_cases hb : b ≤ a
    · rw [Nat.cast_sub hb,max_eq_right (sub_nonneg.mpr (by exact_mod_cast hb))]
    · rw [Nat.sub_eq_zero_of_le (by omega : a≤b),Nat.cast_zero,max_eq_left (by omega)]
  cases q with
  | none => simpa [middleSlotScore] using H c cutoff
  | some q =>
    simp only [middleSlotScore,Option.getD_some,Nat.sub_sub]
    rw [H]
    push_cast
    congr 1
    ring

theorem middleObservedPenalty_le_strip_model (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (hp2 : 2 < p) (hsq : 46*n < p^2) (q : Option ℕ) (cutoff : ℕ)
    (r : Fin (p/2+1)) (hr : r ∉ radiusWallSet n p hp) :
    middleObservedPenalty n p hp r q cutoff ≤
      (middleStripPenalty q cutoff (certificatePoleHits r.val p n).toNat
        (4+certificatePoleHits r.val p n-countZeros r.val p n-baseScore p n).toNat : ℤ) := by
  have hM := off_radiusWall_pole_count hr
  have hZ := off_radiusWall_zero_count hr
  have hβ := normalization_eq_middleBaseScore n p hp2 hsq
  have hr₀ : r.val ≠ 0 := by
    intro he
    have hm : (0:ℤ) ∈ signedRoomWalls := by simp [signedRoomWalls]
    exact (not_modEq_of_not_radiusWall hr hm) (by simp [he])
  unfold middleObservedPenalty middleStripPenalty
  simp only [hM,hZ,diagonalClassCost,hβ, evenFoldSlotDegree,ite_eq_right hr₀]
  rw [Nat.cast_sum]
  have hC (x : ℤ) : (x.toNat : ℤ) = max 0 x := by
    by_cases hx : 0 ≤ x
    · rw [Int.toNat_of_nonneg hx,max_eq_right hx]
    · have hxl : x ≤ 0 := le_of_not_ge hx
      rw [Int.toNat_eq_zero.mpr hxl,Nat.cast_zero,max_eq_left hxl]
  set M := certificatePoleHits r.val p n
  set c := 4+M-countZeros r.val p n-baseScore p n
  have hle := fiberDegree_le_poleAliasMultiplicity n p hp r
  rw [hM] at hle
  have hN : fiberDegree n p hp r ≤ M.toNat := by omega
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => max (0:ℤ)
    (max 0 c-2*((a:ℤ)-(min a (q.getD (140*n/p)) : ℕ))-cutoff)) (fiberDegree n p hp r)]
  calc
    _ ≤ ∑ a ∈ range (fiberDegree n p hp r), ((middleSlotScore q c.toNat a-cutoff : ℕ) : ℤ) := by
      apply sum_le_sum
      intro a _
      rw [middleSlotScore_cast,hC]
      apply max_le_max_left
      cases q with
      | none =>
        simp only [Option.getD_none,Nat.sub_self,Nat.cast_zero,mul_zero,sub_zero]
        have hm : ((min a (140*n/p) : ℕ) : ℤ) ≤ a := by exact_mod_cast min_le_left a (140*n/p)
        linarith
      | some q =>
        simp only [Option.getD_some]
        have hh : (a:ℤ)-(min a q : ℕ) = ((a-q : ℕ) : ℤ) := by omega
        rw [hh]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hN) (fun a _ _ => Int.natCast_nonneg _)

end OddZetaFour.G46.Arithmetic
