import OddZetaFour.G46.Arithmetic.ShortStripGeometry

/-! On a named open strip the five inputs to the short penalty agree at all
scalings in the same frequency room. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate

private theorem foldl_congr_member {α β : Type*} {l : List α} {f g : β → α → β}
    (h : ∀ s x, x ∈ l → f s x = g s x) (a : β) :
    l.foldl f a = l.foldl g a := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldl_cons,h a x List.mem_cons_self]
    exact ih (fun s y hmem => h s y (List.mem_cons_of_mem _ hmem)) _

private theorem signed_endpoint {e : ℤ} (he : e ∈ endpoints) :
    e ∈ signedRoomWalls ∧ -e ∈ signedRoomWalls := by
  unfold signedRoomWalls
  rw [List.cons_append]
  exact ⟨List.mem_cons_of_mem _ (List.mem_append_left _ he),
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,he,rfl⟩))⟩

private theorem radius_in_endpoints {v : ℤ×ℤ} (hv : v ∈ radii) :
    v.1 ∈ endpoints ∧ 0 < v.1 := by
  have h : radii.all (fun w => decide (w.1 ∈ endpoints ∧ 0 < w.1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h v hv)

private theorem zeroBand_in_endpoints {v : ℤ×ℤ} (hv : v ∈ zeroBands) :
    v.1 ∈ endpoints ∧ v.2 ∈ endpoints ∧ v.1 < v.2 := by
  have h : zeroBands.all (fun w => decide (w.1 ∈ endpoints ∧ w.2 ∈ endpoints ∧ w.1 < w.2)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h v hv)

theorem ShortRoomGrid.floor_frequency {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    (G : ShortRoomGrid a b) (v : ℕ) (hv : v ∈ roomFrequencies) :
    (v : ℤ)*G.D/G.p = roomFloor b v := by
  have h := room_floor_eq hc G.freq hv
  have hfrac : (((v : ℤ)*G.D : ℤ) : ℝ)/(G.p : ℝ) =
      (v : ℝ)/((G.p : ℝ)/(G.D : ℝ)) := by
    push_cast
    rw [div_div_eq_mul_div]
  rw [← roomWall_floor_ediv _ _ G.hp,hfrac,h]

theorem shortPenalty_room_constant {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    (G H : ShortRoomGrid a b) (x y : RoomWall) (hx : x.Good) (hy : y.Good)
    (hG : (G.eval x,G.eval y) ∈ shortGridStrips G.p G.D)
    (hH : (H.eval x,H.eval y) ∈ shortGridStrips H.p H.D)
    (q : ℕ) (cutoff : ℤ) (isolated : Bool) :
    shortPenalty (G.sample x y) G.p G.D q cutoff isolated =
      shortPenalty (H.sample x y) H.p H.D q cutoff isolated := by
  have cmp (e j : ℤ) (he : e ∈ signedRoomWalls) :
      (G.sample x y < e*G.D+j*G.p ↔ H.sample x y < e*H.D+j*H.p) ∧
      (e*G.D+j*G.p < G.sample x y ↔ e*H.D+j*H.p < H.sample x y) :=
    ShortRoomGrid.sample_lt_transfer hc G H x y (.translated e j) hx hy he hG hH
  have hfloor (e f : ℤ) (he : e ∈ signedRoomWalls) (hf : f ∈ signedRoomWalls) (hef : e < f) :
      (f-e)*G.D/G.p = (f-e)*H.D/H.p := by
    have hf' : (((f-e).toNat : ℕ) : ℤ) = f-e := Int.toNat_of_nonneg (by omega)
    rw [← hf', G.floor_frequency hc _ (roomFrequency_of_walls he hf hef),
      H.floor_frequency hc _ (roomFrequency_of_walls he hf hef)]
  have hnorm₁ : radii.foldl (fun s (v,m) => s+m*(2*v*G.D/G.p)) 0 =
      radii.foldl (fun s (v,m) => s+m*(2*v*H.D/H.p)) 0 := by
    apply foldl_congr_member
    rintro s ⟨v,m⟩ hv
    obtain ⟨hmem,hpos⟩ := radius_in_endpoints hv
    obtain ⟨hposmem,hnegmem⟩ := signed_endpoint hmem
    have he := hfloor (-v) v hnegmem hposmem (by omega)
    simpa only [show v- -v = 2*v by ring] using congrArg (fun t => s+m*t) he
  have hnorm₂ : zeroBands.foldl (fun s (u,v) => s+2*((v-u)*G.D/G.p)) 0 =
      zeroBands.foldl (fun s (u,v) => s+2*((v-u)*H.D/H.p)) 0 := by
    apply foldl_congr_member
    rintro s ⟨u,v⟩ hv
    obtain ⟨h₁,h₂,hlt⟩ := zeroBand_in_endpoints hv
    dsimp only at h₁ h₂ hlt ⊢
    rw [hfloor u v (signed_endpoint h₁).1 (signed_endpoint h₂).1 hlt]
  have hm₁ : Certificate.multiplicity (G.sample x y) G.D =
      Certificate.multiplicity (H.sample x y) H.D := by
    unfold Certificate.multiplicity
    apply foldl_congr_member
    rintro s ⟨v,m⟩ hv
    apply if_congr _ rfl rfl
    simpa only [zero_mul,add_zero] using
      (cmp v 0 (signed_endpoint (radius_in_endpoints hv).1).1).1
  have hm₂ : Certificate.multiplicity (G.p-G.sample x y) G.D =
      Certificate.multiplicity (H.p-H.sample x y) H.D := by
    unfold Certificate.multiplicity
    apply foldl_congr_member
    rintro s ⟨v,m⟩ hv
    apply if_congr _ rfl rfl
    have h := (cmp (-v) 1 (signed_endpoint (radius_in_endpoints hv).1).2).2
    simp only [neg_mul,one_mul] at h
    omega
  have hz : countZeros (G.sample x y) G.p G.D = countZeros (H.sample x y) H.p H.D := by
    unfold countZeros
    apply foldl_congr_member
    rintro s ⟨u,v⟩ hv
    obtain ⟨hu,hv,_⟩ := zeroBand_in_endpoints hv
    dsimp only at hu hv ⊢
    obtain ⟨ha,hna⟩ := signed_endpoint hu
    obtain ⟨hb,hnb⟩ := signed_endpoint hv
    unfold hits
    rw [G.sample_ediv_eq hc H x y hx hy hG hH _ ha,
      G.sample_ediv_eq hc H x y hx hy hG hH _ hb,
      G.sample_ediv_eq hc H x y hx hy hG hH _ hna,
      G.sample_ediv_eq hc H x y hx hy hG hH _ hnb]
  have heval : evalZeros (G.p-G.sample x y) G.D = evalZeros (H.p-H.sample x y) H.D := by
    unfold evalZeros
    apply foldl_congr_member
    rintro s ⟨u,v⟩ hv
    obtain ⟨hu,hv,_⟩ := zeroBand_in_endpoints hv
    apply if_congr _ rfl rfl
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    have h₁ := (cmp (-u) 1 (signed_endpoint hu).2).1
    have h₂ := (cmp (-v) 1 (signed_endpoint hv).2).2
    simp only [neg_mul,one_mul] at h₁ h₂
    omega
  have hreg : ((31*G.D+G.sample x y)/G.p == 0) =
      ((31*H.D+H.sample x y)/H.p == 0) := by
    have hsG : 0 ≤ G.sample x y := G.sample_nonneg x y hG
    have hsH : 0 ≤ H.sample x y := H.sample_nonneg x y hH
    have h := (cmp (-31) 1 ((signed_endpoint (e := 31) (by decide)).2)).1
    have hDG := G.hD
    have hDH := H.hD
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Int.ediv_eq_iff_of_pos G.hp, Int.ediv_eq_iff_of_pos H.hp,
      zero_mul,zero_add,one_mul] 
    norm_num at h
    omega
  unfold shortPenalty
  dsimp only
  rw [hnorm₁,hnorm₂,hm₁,hm₂,hz,heval,hreg]

end OddZetaFour.G46.Arithmetic
