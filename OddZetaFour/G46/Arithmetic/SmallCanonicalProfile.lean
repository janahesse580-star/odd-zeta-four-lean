import OddZetaFour.G46.Arithmetic.SmallAffineStrips
import Mathlib.Data.List.Sort

/-! The complete canonical wall partition of a validated small room and
its affine period profiles. -/

noncomputable section

open Set MeasureTheory

namespace OddZetaFour.G46.Arithmetic

open Certificate

def smallInternalSlopes : List ℤ := endpoints ++ endpoints.map Neg.neg

private theorem smallInternalSlopes_nodup : smallInternalSlopes.Nodup := by decide +kernel

private theorem smallInternalSlopes_nonzero :
    smallInternalSlopes.all (fun e => e != 0) = true := by decide +kernel

def smallSortedWalls (t : ℝ) : List SmallAffineWall :=
  (smallInternalSlopes.map (smallWallRep t)).mergeSort (fun l h => smallWallAt l t ≤ smallWallAt h t)

def smallSegmentsFrom (l : SmallAffineWall) :
    List SmallAffineWall → List (SmallAffineWall × SmallAffineWall)
  | [] => [(l,(0,1))]
  | h::hs => (l,h)::smallSegmentsFrom h hs

def smallCanonicalSegments (t : ℝ) : List (SmallAffineWall × SmallAffineWall) :=
  smallSegmentsFrom (0,0) (smallSortedWalls t)

private theorem small_mem_sortedWalls {t : ℝ} {w : SmallAffineWall} :
    w ∈ smallSortedWalls t ↔ ∃ e ∈ smallInternalSlopes, smallWallRep t e = w := by
  unfold smallSortedWalls
  rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map]

private theorem small_rep_pairwise_le (t : ℝ) :
    (smallSortedWalls t).Pairwise (fun l h => smallWallAt l t ≤ smallWallAt h t) := by
  unfold smallSortedWalls
  let cmp (l h : SmallAffineWall) := decide (smallWallAt l t ≤ smallWallAt h t)
  have htrans (a b c : SmallAffineWall) (h₁ : cmp a b = true) (h₂ : cmp b c = true) :
      cmp a c = true := by
    simpa only [cmp,decide_eq_true_eq] using
      (of_decide_eq_true h₁).trans (of_decide_eq_true h₂)
  have htot (a b : SmallAffineWall) : (cmp a b || cmp b a) = true := by
    simpa only [cmp,Bool.or_eq_true,decide_eq_true_eq] using
      (le_total (smallWallAt a t) (smallWallAt b t))
  exact (List.pairwise_mergeSort htrans htot _).imp (fun h => of_decide_eq_true h)

private theorem small_rep_pairwise_lt {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t : ℝ} (ht : t ∈ Ioo (endpoint a) (endpoint b)) :
    (smallSortedWalls t).Pairwise (fun l h => smallWallAt l t < smallWallAt h t) := by
  have hP := small_rep_pairwise_le t
  have hN : (smallSortedWalls t).Nodup := by
    unfold smallSortedWalls
    apply (List.mergeSort_perm _ _).nodup_iff.mpr
    exact smallInternalSlopes_nodup.map (fun e f h => congrArg Prod.fst h)
  rw [List.pairwise_iff_getElem] at hP ⊢
  intro i j hi hj hij
  have hle := hP i j hi hj hij
  have hiMem := small_mem_sortedWalls.mp (List.getElem_mem hi)
  have hjMem := small_mem_sortedWalls.mp (List.getElem_mem hj)
  obtain ⟨e,he,hleq⟩ := hiMem
  obtain ⟨f,hf,hreq⟩ := hjMem
  have hef : e ≠ f := by
    intro heq
    subst f
    have hEq := hleq.symm.trans hreq
    exact hij.ne (hN.eq_of_getElem_eq hi hj hEq)
  have heW : e ∈ signedRoomWalls := List.mem_cons_of_mem _ he
  have hfW : f ∈ signedRoomWalls := List.mem_cons_of_mem _ hf
  apply lt_of_le_of_ne hle
  rw [← hleq, ← hreq]
  rcases lt_or_gt_of_ne hef with h | h
  · exact smallRoom_distinct_wall_values hc ht heW hfW h _ _
  · exact (smallRoom_distinct_wall_values hc ht hfW heW h _ _).symm

private theorem small_sortedWall_range {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t : ℝ} (ht : t ∈ Ioo (endpoint a) (endpoint b)) {w : SmallAffineWall}
    (hw : w ∈ smallSortedWalls t) :
    w.1 ∈ signedRoomWalls ∧ 0 < smallWallAt w t ∧ smallWallAt w t < 1 := by
  obtain ⟨e,he,rfl⟩ := small_mem_sortedWalls.mp hw
  have heW : e ∈ signedRoomWalls := List.mem_cons_of_mem _ he
  have he0 : e ≠ 0 := by
    have h := List.all_eq_true.mp smallInternalSlopes_nonzero e he
    simpa using h
  obtain ⟨hl,hh⟩ := smallRoom_wallRep_range hc ht ht heW
  have h0 : (0 : ℤ) ∈ signedRoomWalls := by decide +kernel
  have hne : smallWallAt (smallWallRep t e) t ≠ smallWallAt (0,0) t := by
    rcases lt_or_gt_of_ne he0 with h | h
    · exact smallRoom_distinct_wall_values hc ht heW h0 h _ _
    · exact (smallRoom_distinct_wall_values hc ht h0 heW h _ _).symm
  have hp : 0 < smallWallAt (smallWallRep t e) t := by
    apply lt_of_le_of_ne hl
    simpa [smallWallAt] using hne.symm
  exact ⟨heW,hp,hh⟩

private theorem small_chain_from (t : ℝ) (l : SmallAffineWall) (xs : List SmallAffineWall)
    (hl : l.1 ∈ signedRoomWalls) (hl0 : 0 ≤ smallWallAt l t) (hl1 : smallWallAt l t < 1)
    (hs : xs.Pairwise (fun u v => smallWallAt u t < smallWallAt v t))
    (hmem : ∀ w ∈ xs, w.1 ∈ signedRoomWalls ∧
      smallWallAt l t < smallWallAt w t ∧ smallWallAt w t < 1)
    (hcover : ∀ e ∈ signedRoomWalls,
      smallWallAt (smallWallRep t e) t ≤ smallWallAt l t ∨ smallWallRep t e ∈ xs) :
    SmallAffineChain t l (smallSegmentsFrom l xs) := by
  induction xs generalizing l with
  | nil =>
    unfold smallSegmentsFrom
    apply SmallAffineChain.cons _ SmallAffineChain.nil
    refine ⟨hl,by decide +kernel,hl0,by simp [smallWallAt],?_,?_⟩
    · simpa [smallWallAt] using hl1
    · intro e he
      exact Or.inl ((hcover e he).resolve_right (by simp))
  | cons h xs ih =>
    obtain ⟨hbefore,hs'⟩ := List.pairwise_cons.mp hs
    obtain ⟨hh,hlh,hh1⟩ := hmem h List.mem_cons_self
    unfold smallSegmentsFrom
    apply SmallAffineChain.cons
    · refine ⟨hl,hh,hl0,hh1.le,hlh,?_⟩
      intro e he
      rcases hcover e he with heL | heR
      · exact Or.inl heL
      · rcases List.mem_cons.mp heR with heq | hin
        · exact Or.inr (heq ▸ le_rfl)
        · exact Or.inr (hbefore _ hin).le
    · exact ih h hh (hl0.trans hlh.le) hh1 hs'
        (fun w hw => ⟨(hmem w (List.mem_cons_of_mem _ hw)).1,
          hbefore w hw,(hmem w (List.mem_cons_of_mem _ hw)).2.2⟩)
        (fun e he => by
          rcases hcover e he with heL | heR
          · exact Or.inl (heL.trans hlh.le)
          · rcases List.mem_cons.mp heR with heq | hin
            · exact Or.inl (heq ▸ le_rfl)
            · exact Or.inr hin)

theorem smallCanonicalChain {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t : ℝ} (ht : t ∈ Ioo (endpoint a) (endpoint b)) :
    SmallAffineChain t (0,0) (smallCanonicalSegments t) := by
  unfold smallCanonicalSegments
  apply small_chain_from t (0,0) (smallSortedWalls t) (by decide +kernel)
    (by simp [smallWallAt]) (by simp [smallWallAt]) (small_rep_pairwise_lt hc ht)
  · intro w hw
    simpa only [smallWallAt, Int.cast_zero, zero_mul,zero_add] using small_sortedWall_range hc ht hw
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl (by simp [smallWallRep,smallWallAt])
    · exact Or.inr (small_mem_sortedWalls.mpr ⟨e,he,rfl⟩)

/-- On an open room, the canonical affine moment represents the true
period integral for every real transform of the integer score. -/
theorem small_period_integral_eq_canonical {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t u : ℝ} (ht : t ∈ Ioo (endpoint a) (endpoint b)) (hu : u ∈ Ioo (endpoint a) (endpoint b))
    (F : ℤ → ℝ) :
    (∫ z in (0 : ℝ)..1, F (smallPeriodicScore u z)) =
      smallAffineMeasure F t u (smallCanonicalSegments t) := by
  simpa only [smallWallAt,Int.cast_zero,zero_mul,zero_add] using
    (smallAffineChain_integral hc ht hu F (smallCanonicalChain hc ht)).2

end OddZetaFour.G46.Arithmetic
