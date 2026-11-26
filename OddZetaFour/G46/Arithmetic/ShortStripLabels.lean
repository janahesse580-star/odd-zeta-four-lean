import OddZetaFour.G46.Arithmetic.ShortAffineWalls

/-! Sorting the same wall labels at any interior frequency gives the same
list of adjacent labels. Actual widths are obtained by integer evaluation. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate
open OddZetaSix.B40a.Cert (insertZ increasingZ adjacent)

private theorem endpoint_good {e : ℤ} (he : e ∈ endpoints) :
    e ∈ signedRoomWalls ∧ -e ∈ signedRoomWalls ∧ 0 < e := by
  have hpos : endpoints.all (fun x => decide (0<x)) = true := by decide +kernel
  exact ⟨by simp [signedRoomWalls,he],by
    simp only [signedRoomWalls,List.mem_cons,List.mem_append,List.mem_map]
    exact Or.inr ⟨e,he,rfl⟩,of_decide_eq_true (List.all_eq_true.mp hpos _ he)⟩

private def foldWallPos (b : Endpt) (e : ℤ) : RoomWall :=
  .translated e (-(roomFloor b e.toNat : ℤ))

private def foldWallNeg (b : Endpt) (e : ℤ) : RoomWall :=
  .translated (-e) ((roomFloor b e.toNat : ℤ)+1)

def chosenRoomWall (b : Endpt) (p₀ D₀ e : ℤ) : RoomWall :=
  if (foldWallPos b e).grid p₀ D₀ < (foldWallNeg b e).grid p₀ D₀
  then foldWallPos b e else foldWallNeg b e

theorem chosenRoomWall_good (b : Endpt) (p₀ D₀ : ℤ) {e : ℤ} (he : e ∈ endpoints) :
    (chosenRoomWall b p₀ D₀ e).Good := by
  unfold chosenRoomWall
  obtain ⟨h₁,h₂,_⟩ := endpoint_good he
  split_ifs
  · exact h₁
  · exact h₂

theorem chosenRoomWall_eval {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {p₀ D₀ p D : ℤ} (hD₀ : 0 < D₀) (hD : 0 < D) (he₀ : 2∣p₀) (he : 2∣p) (hp : 0 < p)
    (hP₀ : (p₀ : ℝ)/(D₀ : ℝ) ∈ Set.Ioo (endpoint a) (endpoint b))
    (hP : (p : ℝ)/(D : ℝ) ∈ Set.Ioo (endpoint a) (endpoint b))
    {e : ℤ} (hem : e ∈ endpoints) :
    (chosenRoomWall b p₀ D₀ e).grid p D = min ((e*D)%p) ((-e*D)%p) := by
  obtain ⟨hg₁,hg₂,hepos⟩ := endpoint_good hem
  obtain ⟨hpos,hneg⟩ := roomWall_ediv_pair hc hp hD hP hg₁ hepos
  have hpv : (foldWallPos b e).grid p D = (e*D)%p := by
    rw [Int.emod_def,hpos]
    simp only [foldWallPos,RoomWall.grid,neg_mul]
    ring
  have hnv : (foldWallNeg b e).grid p D = (-e*D)%p := by
    rw [Int.emod_def,hneg]
    simp only [foldWallNeg,RoomWall.grid]
    ring
  have hcmp := roomWall_grid_lt_iff hc hD₀ hD he₀ he hP₀ hP
    (x := foldWallPos b e) (y := foldWallNeg b e) hg₁ hg₂
  unfold chosenRoomWall
  split_ifs with h
  · rw [hpv, min_eq_left (by simpa only [hpv,hnv] using (hcmp.mp h).le)]
  · rw [hnv, min_eq_right (by simpa only [hpv,hnv] using le_of_not_gt (mt hcmp.mpr h))]

def roomWallLabels (b : Endpt) (p₀ D₀ : ℤ) : List RoomWall :=
  .translated 0 0 :: .half :: endpoints.map (chosenRoomWall b p₀ D₀)

theorem roomWallLabels_good (b : Endpt) (p₀ D₀ : ℤ) :
    ∀ x ∈ roomWallLabels b p₀ D₀, x.Good := by
  intro x hx
  simp only [roomWallLabels,List.mem_cons,List.mem_map] at hx
  rcases hx with rfl | rfl | ⟨e,he,rfl⟩
  · simp [RoomWall.Good,signedRoomWalls]
  · trivial
  · exact chosenRoomWall_good b p₀ D₀ he

theorem roomWallLabels_eval {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {p₀ D₀ p D : ℤ} (hD₀ : 0 < D₀) (hD : 0 < D) (he₀ : 2∣p₀) (he : 2∣p) (hp : 0 < p)
    (hP₀ : (p₀ : ℝ)/(D₀ : ℝ) ∈ Set.Ioo (endpoint a) (endpoint b))
    (hP : (p : ℝ)/(D : ℝ) ∈ Set.Ioo (endpoint a) (endpoint b)) :
    (roomWallLabels b p₀ D₀).map (RoomWall.grid p D) = shortGridWalls p D := by
  simp only [roomWallLabels,shortGridWalls,List.map_cons,RoomWall.grid,List.map_map,
    zero_mul,zero_add]
  congr 2
  apply List.map_congr_left
  intro e he'
  exact chosenRoomWall_eval hc hD₀ hD he₀ he hp hP₀ hP he'

private def insertWallLabel (p₀ D₀ : ℤ) (x : RoomWall) : List RoomWall → List RoomWall
  | [] => [x]
  | y :: ys => if x.grid p₀ D₀ < y.grid p₀ D₀ then x::y::ys
    else if x.grid p₀ D₀ == y.grid p₀ D₀ then y::ys
    else y :: insertWallLabel p₀ D₀ x ys

private theorem insertWallLabel_good (p₀ D₀ : ℤ) (x : RoomWall) (hx : x.Good)
    (ys : List RoomWall) (hy : ∀ y ∈ ys, y.Good) :
    ∀ z ∈ insertWallLabel p₀ D₀ x ys, z.Good := by
  induction ys with
  | nil => simpa [insertWallLabel] using hx
  | cons y ys ih =>
    have hya := hy y (by simp)
    have hys : ∀ t ∈ ys, t.Good := fun t ht => hy t (List.mem_cons_of_mem _ ht)
    intro t ht
    unfold insertWallLabel at ht
    split_ifs at ht
    · rcases List.mem_cons.mp ht with rfl | h
      · exact hx
      · exact hy t h
    · exact hy t ht
    · rcases List.mem_cons.mp ht with rfl | h
      · exact hya
      · exact ih hys t h

private theorem insertWallLabel_eval (p₀ D₀ p D : ℤ)
    (hl : ∀ {x y : RoomWall}, x.Good → y.Good →
      (x.grid p₀ D₀ < y.grid p₀ D₀ ↔ x.grid p D < y.grid p D))
    (he : ∀ {x y : RoomWall}, x.Good → y.Good →
      (x.grid p₀ D₀ = y.grid p₀ D₀ ↔ x.grid p D = y.grid p D))
    (x : RoomWall) (hx : x.Good) (ys : List RoomWall) (hy : ∀ y ∈ ys, y.Good) :
    (insertWallLabel p₀ D₀ x ys).map (RoomWall.grid p D) =
      insertZ (x.grid p D) (ys.map (RoomWall.grid p D)) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have hy₀ := hy y (by simp)
    have ht : ∀ t ∈ ys, t.Good := fun t ht => hy t (List.mem_cons_of_mem _ ht)
    simp only [insertWallLabel,List.map_cons,insertZ,beq_iff_eq,
      hl hx hy₀,he hx hy₀]
    split_ifs <;> simp [ih ht]

private theorem sortWallLabels_eval_aux (p₀ D₀ p D : ℤ)
    (hl : ∀ {x y : RoomWall}, x.Good → y.Good →
      (x.grid p₀ D₀ < y.grid p₀ D₀ ↔ x.grid p D < y.grid p D))
    (he : ∀ {x y : RoomWall}, x.Good → y.Good →
      (x.grid p₀ D₀ = y.grid p₀ D₀ ↔ x.grid p D = y.grid p D))
    (xs acc : List RoomWall) (hx : ∀ x ∈ xs, x.Good) (ha : ∀ x ∈ acc, x.Good) :
    (xs.foldl (fun s x => insertWallLabel p₀ D₀ x s) acc).map (RoomWall.grid p D) =
      (xs.map (RoomWall.grid p D)).foldl (fun s x => insertZ x s)
        (acc.map (RoomWall.grid p D)) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    have h₀ := hx x (by simp)
    simp only [List.foldl_cons,List.map_cons]
    rw [ih _ (fun t ht => hx t (List.mem_cons_of_mem _ ht))
      (insertWallLabel_good _ _ _ h₀ _ ha), insertWallLabel_eval _ _ _ _ hl he _ h₀ _ ha]

def orderedRoomWallLabels (b : Endpt) (p₀ D₀ : ℤ) : List RoomWall :=
  (roomWallLabels b p₀ D₀).foldl (fun s x => insertWallLabel p₀ D₀ x s) []

theorem orderedRoomWallLabels_eval {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {p₀ D₀ p D : ℤ} (hD₀ : 0 < D₀) (hD : 0 < D) (he₀ : 2∣p₀) (he : 2∣p) (hp : 0 < p)
    (hP₀ : (p₀ : ℝ)/(D₀ : ℝ) ∈ Set.Ioo (endpoint a) (endpoint b))
    (hP : (p : ℝ)/(D : ℝ) ∈ Set.Ioo (endpoint a) (endpoint b)) :
    (orderedRoomWallLabels b p₀ D₀).map (RoomWall.grid p D) =
      increasingZ (shortGridWalls p D) := by
  rw [orderedRoomWallLabels]
  rw [sortWallLabels_eval_aux p₀ D₀ p D
    (fun hx hy => roomWall_grid_lt_iff hc hD₀ hD he₀ he hP₀ hP hx hy)
    (fun hx hy => roomWall_grid_eq_iff hc hD₀ hD he₀ he hP₀ hP hx hy)
    _ [] (roomWallLabels_good _ _ _) (by simp),
    roomWallLabels_eval hc hD₀ hD he₀ he hp hP₀ hP]
  rfl

private theorem orderedRoomWallLabels_good_aux (p D : ℤ)
    (xs acc : List RoomWall) (hx : ∀ x ∈ xs, x.Good) (ha : ∀ x ∈ acc, x.Good) :
    ∀ z ∈ xs.foldl (fun s y => insertWallLabel p D y s) acc, z.Good := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
    exact ih _ (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (insertWallLabel_good _ _ _ (hx x (by simp)) _ ha)

def roomStripLabels (b : Endpt) (p₀ D₀ : ℤ) : List (RoomWall × RoomWall) :=
  let l := orderedRoomWallLabels b p₀ D₀
  l.zip (l.drop 1)

theorem roomStripLabels_good (b : Endpt) (p₀ D₀ : ℤ) (xy : RoomWall × RoomWall)
    (h : xy ∈ roomStripLabels b p₀ D₀) : xy.1.Good ∧ xy.2.Good := by
  have hg := orderedRoomWallLabels_good_aux p₀ D₀ _ [] (roomWallLabels_good b p₀ D₀)
    (by simp)
  have h' := List.of_mem_zip h
  exact ⟨hg _ h'.1,hg _ (List.mem_of_mem_drop h'.2)⟩

private theorem map_adjacent_labels (l : List RoomWall) (f : RoomWall → ℤ) :
    (l.zip (l.drop 1)).map (fun z => (f z.1,f z.2)) = adjacent (l.map f) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases l with
    | nil => rfl
    | cons y ys =>
      change (f x,f y) :: ((y::ys).zip ((y::ys).drop 1)).map
          (fun z => (f z.1,f z.2)) = (f x,f y) :: adjacent ((y::ys).map f)
      rw [ih]

theorem roomStripLabels_eval {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {p₀ D₀ p D : ℤ} (hD₀ : 0 < D₀) (hD : 0 < D) (he₀ : 2∣p₀) (he : 2∣p) (hp : 0 < p)
    (hP₀ : (p₀ : ℝ)/(D₀ : ℝ) ∈ Set.Ioo (endpoint a) (endpoint b))
    (hP : (p : ℝ)/(D : ℝ) ∈ Set.Ioo (endpoint a) (endpoint b)) :
    (roomStripLabels b p₀ D₀).map
      (fun z => (z.1.grid p D,z.2.grid p D)) = shortGridStrips p D := by
  rw [roomStripLabels]
  rw [map_adjacent_labels,orderedRoomWallLabels_eval hc hD₀ hD he₀ he hp hP₀ hP,
    shortGridStrips,segments_eq_sorted_adjacent]

end OddZetaFour.G46.Arithmetic
