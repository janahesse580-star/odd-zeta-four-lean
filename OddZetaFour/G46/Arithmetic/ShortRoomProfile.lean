import OddZetaFour.G46.Arithmetic.ShortRoomPenalty
import OddZetaFour.G46.Arithmetic.ShortRowLayers

/-! The certified short numerator is affine after normalization, because
every strip has affine width and constant integer cost. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Certificate Finset

private def stripCostAt {a b : Endpt} (G : ShortRoomGrid a b)
    (q : ℕ) (cutoff : ℤ) (iso : Bool) (w : RoomWall × RoomWall) :=
  shortPenalty (G.sample w.1 w.2) G.p G.D q cutoff iso

def shortRoomProfile (r : ShortRow) (R : ShortRoomGrid r.a r.b) (P : ℝ) : ℝ :=
  (∑ j ∈ range (roomFloor r.b 140-r.q), (140-(r.q+j+1 : ℕ)*P)) -
    70*r.cutoff + ((roomStripLabels r.b R.p R.D).map (fun w =>
      (w.2.value P-w.1.value P)*(stripCostAt R r.q r.cutoff
        (31*r.a.den ≤ r.a.num) w : ℝ))).sum

private theorem foldl_add_weight_eq {α : Type*} (xs : List α) (F : α → ℤ) (a : ℤ) :
    xs.foldl (fun s x => s+F x) a = a+(xs.map F).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]

private theorem cast_listSum_mul {α : Type*} (xs : List α) (F : α → ℤ) (B : α → ℝ) (D : ℝ)
    (h : ∀ x ∈ xs, (F x : ℝ) = D*B x) :
    ((xs.map F).sum : ℝ) = D*(xs.map B).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have ht : ∀ z ∈ xs, (F z : ℝ) = D*B z := fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons,List.sum_cons,Int.cast_add,h x (List.mem_cons_self),ih ht,mul_add]

private theorem grid_mul_value {a b : Endpt} (G : ShortRoomGrid a b) (w : RoomWall) :
    (G.eval w : ℝ) = G.D*w.value ((G.p : ℝ)/(G.D : ℝ)) := by
  have hd : (G.D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr G.hD.ne'
  have h := roomWall_grid_normalized G.p G.D G.hD G.p2 w
  rw [div_eq_iff hd] at h
  simpa only [ShortRoomGrid.eval,mul_comm] using h

theorem shortNumeratorAt_eq_shortRoomProfile (r : ShortRow)
    (hc : checkRoomFrequencies r.a r.b = true)
    (R G : ShortRoomGrid r.a r.b) :
    (shortNumeratorAt r G.p G.D : ℝ) =
      G.D*shortRoomProfile r R ((G.p : ℝ)/(G.D : ℝ)) := by
  let P : ℝ := (G.p : ℝ)/(G.D : ℝ)
  let L := roomStripLabels r.b R.p R.D
  let iso : Bool := 31*r.a.den ≤ r.a.num
  have hL (U : ShortRoomGrid r.a r.b) :
      L.map (fun w => (U.eval w.1,U.eval w.2)) = shortGridStrips U.p U.D :=
    roomStripLabels_eval hc R.hD U.hD R.p2 U.p2 U.hp R.freq U.freq
  have hscore (w : RoomWall × RoomWall) (hw : w ∈ L) :
      stripCostAt G r.q r.cutoff iso w = stripCostAt R r.q r.cutoff iso w := by
    obtain ⟨hx,hy⟩ := roomStripLabels_good r.b R.p R.D w hw
    have H (U : ShortRoomGrid r.a r.b) :
        (U.eval w.1,U.eval w.2) ∈ shortGridStrips U.p U.D :=
      hL U ▸ List.mem_map_of_mem hw
    exact shortPenalty_room_constant hc G R w.1 w.2 hx hy (H G) (H R) _ _ _
  have hd : (G.D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr G.hD.ne'
  have hp : (G.D : ℝ)*P = G.p := by rw [mul_comm]; exact div_mul_cancel₀ _ hd
  have hbasis : (shortBasisAt G.p G.D r.q : ℝ) =
      G.D*(∑ j ∈ range (roomFloor r.b 140-r.q), (140-(r.q+j+1 : ℕ)*P)) := by
    have he := G.floor_frequency hc 140 (by decide)
    norm_num at he
    rw [shortBasisAt_eq_sum,he,Int.toNat_natCast,Int.cast_sum,mul_sum]
    apply sum_congr rfl
    intro j _
    push_cast
    calc
      _ = 140*(G.D : ℝ)-((r.q : ℝ)+j+1)*((G.D : ℝ)*P) := by rw [hp]
      _ = _ := by ring
  have hpenalty :
      (((shortGridStrips G.p G.D).foldl (fun s (l,u) =>
        s+(u-l)*shortPenalty ((l+u)/2) G.p G.D r.q r.cutoff iso) 0 : ℤ) : ℝ) =
      G.D*(L.map (fun w =>
        (w.2.value P-w.1.value P)*(stripCostAt R r.q r.cutoff iso w : ℝ))).sum := by
    rw [← hL G,List.foldl_map]
    change ((L.foldl (fun s w => s+(G.eval w.2-G.eval w.1)*
      stripCostAt G r.q r.cutoff iso w) 0 : ℤ) : ℝ) = _
    rw [foldl_add_weight_eq,zero_add]
    apply cast_listSum_mul
    intro w hw

    rw [hscore w hw]
    simp only [Int.cast_mul,Int.cast_sub,grid_mul_value]
    ring
  rw [shortNumeratorAt_eq_basis_penalty]
  change ((shortBasisAt G.p G.D r.q - 70*G.D*r.cutoff +
      (shortGridStrips G.p G.D).foldl (fun s (l,u) =>
        s+(u-l)*shortPenalty ((l+u)/2) G.p G.D r.q r.cutoff iso) 0 : ℤ) : ℝ) =
    G.D*shortRoomProfile r R P
  push_cast
  rw [hbasis,hpenalty]
  unfold shortRoomProfile
  change ((G.D : ℝ)*_ - 70*(G.D : ℝ)*_ + (G.D : ℝ)*_) = (G.D : ℝ)*_
  ring

private def IsAffineLine (u : ℝ → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ P, u P = a*P+b

private theorem affine_add {f g : ℝ → ℝ} (hf : IsAffineLine f) (hg : IsAffineLine g) :
    IsAffineLine (fun P => f P+g P) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  refine ⟨a+c,b+d,fun P => ?_⟩
  change f P+g P = _
  rw [ha,hc]
  ring

private theorem affine_sub {f g : ℝ → ℝ} (hf : IsAffineLine f) (hg : IsAffineLine g) :
    IsAffineLine (fun P => f P-g P) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  refine ⟨a-c,b-d,fun P => ?_⟩
  change f P-g P = _
  rw [ha,hc]
  ring

private theorem affine_smul {f : ℝ → ℝ} (hf : IsAffineLine f) (B : ℝ) :
    IsAffineLine (fun P => f P*B) := by
  obtain ⟨a,b,h⟩ := hf
  refine ⟨a*B,b*B,fun P => ?_⟩
  change f P*B = _
  rw [h]
  ring

private theorem affine_wall (w : RoomWall) : IsAffineLine (fun P => w.value P) := by
  cases w with
  | translated e j => exact ⟨j,e,fun P => by simp [RoomWall.value,add_comm]⟩
  | half => exact ⟨1/2,0,fun P => by simp [RoomWall.value]; ring⟩

private theorem affine_listSum {α : Type*} (l : List α) (f : α → ℝ → ℝ)
    (hf : ∀ i, IsAffineLine (f i)) :
    IsAffineLine (fun P => (l.map (fun i => f i P)).sum) := by
  induction l with
  | nil => exact ⟨0,0,by simp⟩
  | cons i l ih => simpa only [List.map_cons,List.sum_cons] using affine_add (hf i) ih

private theorem affine_sum {α : Type*} (s : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i, IsAffineLine (f i)) :
    IsAffineLine (fun P => ∑ i ∈ s, f i P) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,by simp⟩
  | @insert i s hs ih => simpa only [sum_insert hs] using affine_add (hf i) ih

theorem shortRoomProfile_affine (r : ShortRow) (R : ShortRoomGrid r.a r.b) :
    ∃ A B : ℝ, ∀ P, shortRoomProfile r R P = A*P+B := by
  unfold shortRoomProfile
  apply affine_add
  · apply affine_sub
    · apply affine_sum
      intro j
      exact ⟨-((r.q+j+1 : ℕ) : ℝ),140,fun _ => by ring⟩
    · exact ⟨0,70*r.cutoff,by simp⟩
  · apply affine_listSum
    intro w
    exact affine_smul (affine_sub (affine_wall w.2) (affine_wall w.1)) _

end OddZetaFour.G46.Arithmetic
