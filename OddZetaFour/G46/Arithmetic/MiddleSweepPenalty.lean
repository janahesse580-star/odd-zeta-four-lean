import OddZetaFour.G46.Arithmetic.MiddleHistogramDual

/-! Expand the checked sparse histogram at a fixed dual cutoff. This keeps
the verified checker unchanged while exposing individual strip weights. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate Finset

open private insertBin bump addStrip sweep sweepStart baseScore Wall
  Wall.point Wall.poleJump Wall.zeroJump SweepStart.poles SweepStart.roots SweepStart.walls
  from OddZetaFour.G46.Certificate.FastMiddle

/-- The checker discards the nonpositive part of each adjusted slot. -/
def middleSlotScore (q : Option ℕ) (cost i : ℕ) : ℕ :=
  match q with
  | none => cost
  | some q => cost - 2*(i-q)

/-- Total penalty of the slots at one folded radius. -/
def middleStripPenalty (q : Option ℕ) (cutoff quantity cost : ℕ) : ℕ :=
  ∑ i ∈ range quantity, (middleSlotScore q cost i-cutoff)

private theorem middleHistogramExcess_insert (cutoff x c : ℕ) (B : List (ℕ × ℕ)) :
    middleHistogramExcess cutoff (insertBin x c B) =
      middleHistogramExcess cutoff B + c * (x-cutoff) := by
  induction B with
  | nil => simp [insertBin, middleHistogramExcess]
  | cons b B ih =>
    rcases b with ⟨v,d⟩
    rw [insertBin]
    split_ifs with hv he
    · simp only [middleHistogramExcess]
      ring
    · subst v
      simp only [middleHistogramExcess]
      ring
    · simp only [middleHistogramExcess, ih]
      ring

private theorem middleHistogramExcess_bump (cutoff x c : ℕ) (B : List (ℕ × ℕ)) :
    middleHistogramExcess cutoff (bump B x c) =
      middleHistogramExcess cutoff B + c * (x-cutoff) := by
  unfold bump
  split_ifs with h
  · simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | rfl <;> simp
  · exact middleHistogramExcess_insert _ _ _ _

private theorem middleHistogramExcess_bumps (cutoff w c : ℕ) (I : List ℕ)
    (B : List (ℕ × ℕ)) :
    middleHistogramExcess cutoff (I.foldl (fun b i => bump b (c-2*(i+1)) w) B) =
      middleHistogramExcess cutoff B + w*((I.map (fun i => c-2*(i+1)-cutoff)).sum) := by
  induction I generalizing B with
  | nil => simp
  | cons i I ih =>
    simp only [List.foldl_cons,ih,middleHistogramExcess_bump,List.map_cons,List.sum_cons]
    ring

private theorem middleStripPenalty_some_of_le {m q : ℕ} (hm : m ≤ q+1) (cutoff c : ℕ) :
    middleStripPenalty (some q) cutoff m c = m*(c-cutoff) := by
  unfold middleStripPenalty
  calc
    _ = ∑ i ∈ range m, (c-cutoff) := by
      apply sum_congr rfl
      intro i hi
      have h := mem_range.mp hi
      simp [middleSlotScore, Nat.sub_eq_zero_of_le (show i ≤ q by omega)]
    _ = _ := by simp

private theorem middleStripPenalty_some_of_ge {m q : ℕ} (hm : q+1 ≤ m) (cutoff c : ℕ) :
    middleStripPenalty (some q) cutoff m c =
      (q+1)*(c-cutoff) +
        ∑ i ∈ range (min (m-(q+1)) ((c-1)/2)), (c-2*(i+1)-cutoff) := by
  let s := q+1
  have hsum : s+(m-s) = m := Nat.add_sub_of_le hm
  unfold middleStripPenalty
  conv_lhs => rw [← hsum, Finset.sum_range_add]
  have hh : (∑ i ∈ range s, (middleSlotScore (some q) c i-cutoff)) = s*(c-cutoff) :=
    middleStripPenalty_some_of_le (by rfl) _ _
  rw [hh]
  have ht (i : ℕ) : middleSlotScore (some q) c (s+i)-cutoff = c-2*(i+1)-cutoff := by
    have he : s+i-q = i+1 := by dsimp [s]; omega
    simp [middleSlotScore,he]
  simp only [ht]
  congr 1
  symm
  apply sum_subset
  · exact range_mono (min_le_left ..)
  · intro i hi hsmall
    have him := mem_range.mp hi
    have hh : min (m-s) ((c-1)/2) ≤ i := le_of_not_gt (fun h => hsmall (mem_range.mpr h))
    have hc : (c-1)/2 ≤ i := by omega
    omega

private theorem middleHistogramExcess_addStrip (q : Option ℕ)
    (cutoff w m c : ℕ) (B : List (ℕ × ℕ)) :
    middleHistogramExcess cutoff (addStrip q B w m c) =
      middleHistogramExcess cutoff B + w*middleStripPenalty q cutoff m c := by
  unfold addStrip
  by_cases hc : c = 0
  · subst c
    cases q <;> simp [middleStripPenalty,middleSlotScore]
  · rw [ite_eq_right hc]
    cases q with
    | none =>
      simp [middleHistogramExcess_bump,middleStripPenalty,middleSlotScore]
      ring
    | some q =>
      have hlist (u : ℕ) :
          ((List.range u).map (fun i => c-2*(i+1)-cutoff)).sum =
            ∑ i ∈ range u, (c-2*(i+1)-cutoff) := by
        induction u with
        | zero => simp
        | succ u ih => simp [List.range_succ,Finset.sum_range_succ,ih]
      dsimp only
      rw [middleHistogramExcess_bumps,middleHistogramExcess_bump,hlist]
      by_cases hm : m ≤ q+1
      · simp only [min_eq_left hm,Nat.sub_self,zero_min,range_zero,sum_empty, mul_zero,add_zero,
          middleStripPenalty_some_of_le hm cutoff c]
        ring
      · have hm' : q+1 ≤ m := by omega
        rw [middleStripPenalty_some_of_ge hm',min_eq_right hm']
        ring

/-- Endpoints and the frozen local slot counts of a strip. -/
structure MiddleProfileStrip where
  left : ℕ
  right : ℕ
  quantity : ℕ
  cost : ℕ

def MiddleProfileStrip.penalty (s : MiddleProfileStrip) (q : Option ℕ) (cutoff : ℕ) : ℕ :=
  (s.right-s.left) * middleStripPenalty q cutoff s.quantity s.cost

/-- Ordered strips with post-jump pole count and initial cost. -/
def middleSweepStrips (poles cost : ℤ) : List Wall → List MiddleProfileStrip
  | l::r::ws =>
    let poles := poles+Wall.poleJump l
    let cost := cost+Wall.poleJump l-Wall.zeroJump l
    ⟨Wall.point l,Wall.point r,poles.toNat,cost.toNat⟩::middleSweepStrips poles cost (r::ws)
  | _ => []

private theorem middleHistogramExcess_sweep (q : Option ℕ) (cutoff : ℕ)
    (poles cost : ℤ) (B : List (ℕ × ℕ)) (ws : List Wall) :
    middleHistogramExcess cutoff (sweep q poles cost B ws) =
      middleHistogramExcess cutoff B + ((middleSweepStrips poles cost ws).map
        (fun s => s.penalty q cutoff)).sum := by
  induction ws generalizing poles cost B with
  | nil => simp [sweep,middleSweepStrips]
  | cons l ws ih =>
    cases ws with
    | nil => simp [sweep,middleSweepStrips]
    | cons r ws =>
      rw [sweep,middleSweepStrips,ih,middleHistogramExcess_addStrip]
      simp only [List.map_cons,List.sum_cons,MiddleProfileStrip.penalty]
      ring

/-- The strip data present in the verified sweep. -/
def middleProfileStrips (p d : ℕ) : List MiddleProfileStrip :=
  let s := sweepStart p d
  middleSweepStrips (SweepStart.poles s)
    (4+SweepStart.poles s-SweepStart.roots s-baseScore p d) (SweepStart.walls s)

set_option maxHeartbeats 1000000 in
theorem middleSweepBins_excess_eq_strips (p d : ℕ) (q : Option ℕ) (cutoff : ℕ) :
    middleHistogramExcess cutoff (middleSweepBins p d q) =
      ((middleProfileStrips p d).map (fun s => s.penalty q cutoff)).sum := by
  simp only [middleSweepBins,middleProfileStrips,middleHistogramExcess_sweep,
    middleHistogramExcess,zero_add]

end OddZetaFour.G46.Arithmetic
