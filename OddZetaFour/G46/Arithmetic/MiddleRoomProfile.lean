import OddZetaFour.G46.Arithmetic.MiddleActualGrid
import OddZetaFour.G46.Arithmetic.MiddleMovingCounts
import OddZetaFour.G46.Arithmetic.ShortRoomProfile
import OddZetaFour.G46.Arithmetic.MiddleFrequencyCover

/-! The fixed-cutoff strip profile is affine throughout a middle room,
and agrees with the checked greedy value at that room's midpoint. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Certificate Finset
open private baseScore from OddZetaFour.G46.Certificate.FastMiddle
open private middleProfileAtStrip from OddZetaFour.G46.Arithmetic.MiddleActualGrid
open private affine_add affine_smul affine_sub affine_wall affine_listSum grid_mul_value
  from OddZetaFour.G46.Arithmetic.ShortRoomProfile
open private ShortRoomGrid.short_strip_range from OddZetaFour.G46.Arithmetic.ShortStripGeometry

attribute [local irreducible] middleProfileStrips middleSweepBins shortGridStrips roomStripLabels

set_option maxHeartbeats 130000

private def middleStripMass {a b : Endpt} (G : ShortRoomGrid a b)
    (q : Option ℕ) (cutoff : ℕ) (w : RoomWall×RoomWall) : ℕ :=
  let m := certificatePoleHits (G.sample w.1 w.2) G.p.toNat G.D.toNat
  let z := countZeros (G.sample w.1 w.2) G.p G.D
  middleStripPenalty q cutoff m.toNat (4+m-z-baseScore G.p.toNat G.D.toNat).toNat

def middleRoomProfile {a b : Endpt} (R : ShortRoomGrid a b) (q : Option ℕ)
    (cutoff : ℕ) (P : ℝ) : ℝ :=
  70*cutoff + middleBasisRate (roomFloor b 140) q P +
    ((roomStripLabels b R.p R.D).map (fun w =>
      (w.2.value P-w.1.value P)*(middleStripMass R q cutoff w : ℝ))).sum

theorem middleRoomProfile_affine {a b : Endpt} (R : ShortRoomGrid a b) (q : Option ℕ)
    (cutoff : ℕ) : ∃ u v : ℝ, ∀ P, middleRoomProfile R q cutoff P = u*P+v := by
  unfold middleRoomProfile
  apply affine_add
  · apply affine_add
    · exact ⟨0,70*cutoff,by simp⟩
    · exact middleBasisRate_affine _ _
  · apply affine_listSum
    intro w
    exact affine_smul (affine_sub (affine_wall w.2) (affine_wall w.1)) _

private theorem middleProfileStrips_on_grid {a b : Endpt} (G : ShortRoomGrid a b) :
    middleProfileStrips G.p.toNat G.D.toNat =
      (shortGridStrips G.p G.D).map (middleProfileAtStrip G.p.toNat G.D.toNat) := by
  obtain ⟨p,hp⟩ := G.p4
  obtain ⟨d,hd⟩ := G.D4
  have hp₀ : 0 < p := by have := G.hp; omega
  have hd₀ : 0 ≤ d := by have := G.hD; omega
  have hp' : G.p = 4*(p.toNat : ℤ) := by rw [Int.toNat_of_nonneg hp₀.le]; exact hp
  have hd' : G.D = 4*(d.toNat : ℤ) := by rw [Int.toNat_of_nonneg hd₀]; exact hd
  have hpN : G.p.toNat = 4*p.toNat := by
    rw [hp',Int.toNat_mul (by decide : (0 : ℤ) ≤ 4) (Int.natCast_nonneg _),Int.toNat_natCast] <;> rfl
  have hdN : G.D.toNat = 4*d.toNat := by
    rw [hd',Int.toNat_mul (by decide : (0 : ℤ) ≤ 4) (Int.natCast_nonneg _),Int.toNat_natCast] <;> rfl
  rw [hpN,hdN,hp',hd']
  exact middleProfileStrips_eq_grid p.toNat d.toNat (by omega)

private theorem middle_penalty_scaled {a b : Endpt} (G : ShortRoomGrid a b)
    (q : Option ℕ) (cutoff : ℕ) (w : RoomWall×RoomWall)
    (hl : 0 ≤ G.eval w.1) (hr : G.eval w.1 < G.eval w.2) :
    ((middleProfileAtStrip G.p.toNat G.D.toNat (G.eval w.1,G.eval w.2)).penalty q cutoff : ℝ) =
      (G.D : ℝ)*((w.2.value ((G.p:ℝ)/(G.D:ℝ))-w.1.value ((G.p:ℝ)/(G.D:ℝ)))*
        (middleStripMass G q cutoff w : ℝ)) := by
  have h₁ : ((G.eval w.1).toNat : ℤ) = G.eval w.1 := Int.toNat_of_nonneg hl
  have h₂ : ((G.eval w.2).toNat : ℤ) = G.eval w.2 :=
    Int.toNat_of_nonneg (hl.trans hr.le)
  have hle : (G.eval w.1).toNat ≤ (G.eval w.2).toNat := by omega
  have h' (x : ℤ) (hx : 0 ≤ x) : (x.toNat : ℝ) = (x : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hx
  calc
    _ = ((G.eval w.2).toNat-(G.eval w.1).toNat : ℕ) * (middleStripMass G q cutoff w : ℝ) := by
      unfold MiddleProfileStrip.penalty middleProfileAtStrip middleStripMass ShortRoomGrid.sample
      simp only [Nat.cast_mul,Int.toNat_of_nonneg G.hp.le,Int.toNat_of_nonneg G.hD.le]
    _ = _ := by
      rw [Nat.cast_sub hle,h' _ hl,h' _ (hl.trans hr.le),grid_mul_value,grid_mul_value]
      ring

private theorem middle_stripPenalty_mul_grid {a b : Endpt}
    (hc : checkRoomFrequencies a b = true) (R G : ShortRoomGrid a b)
    (q : Option ℕ) (cutoff : ℕ) :
    (middleHistogramExcess cutoff (middleSweepBins G.p.toNat G.D.toNat q) : ℝ) =
      (G.D : ℝ)*((roomStripLabels b R.p R.D).map (fun w =>
        (w.2.value ((G.p:ℝ)/(G.D:ℝ))-w.1.value ((G.p:ℝ)/(G.D:ℝ)))*
          (middleStripMass R q cutoff w : ℝ))).sum := by
  let L := roomStripLabels b R.p R.D
  have hL (U : ShortRoomGrid a b) :
      L.map (fun w => (U.eval w.1,U.eval w.2)) = shortGridStrips U.p U.D :=
    roomStripLabels_eval hc R.hD U.hD R.p2 U.p2 U.hp R.freq U.freq
  have hscore (w : RoomWall×RoomWall) (hw : w∈L) :
      middleStripMass G q cutoff w = middleStripMass R q cutoff w := by
    have hwG : (G.eval w.1,G.eval w.2) ∈ shortGridStrips G.p G.D :=
      hL G ▸ List.mem_map_of_mem hw
    have hwR : (R.eval w.1,R.eval w.2) ∈ shortGridStrips R.p R.D :=
      hL R ▸ List.mem_map_of_mem hw
    obtain ⟨hx,hy⟩ := roomStripLabels_good b R.p R.D w hw
    have ⟨hP,hZ⟩ := middle_foldCounts_across_room hc G R w.1 w.2 hx hy hwG hwR
    simp only [middleStripMass,hP,hZ,middle_baseScore_across_room hc G R]
  rw [middleSweepBins_excess_eq_strips,middleProfileStrips_on_grid G,← hL G,List.map_map,List.map_map]
  change (((L.map fun w => (middleProfileAtStrip G.p.toNat G.D.toNat
    (G.eval w.1,G.eval w.2)).penalty q cutoff).sum : ℕ) : ℝ) = _
  have hwidth (w : RoomWall×RoomWall) (hw : w∈L) :
      0 ≤ G.eval w.1 ∧ G.eval w.1 < G.eval w.2 := by
    have hstrip : (G.eval w.1,G.eval w.2) ∈ shortGridStrips G.p G.D :=
      hL G ▸ List.mem_map_of_mem hw
    exact ⟨(ShortRoomGrid.short_strip_range G _ _ hstrip).1,
      (ShortRoomGrid.short_strip_range G _ _ hstrip).2.1⟩
  have hterm (w : RoomWall×RoomWall) (hw : w ∈ L) :
      ((middleProfileAtStrip G.p.toNat G.D.toNat (G.eval w.1,G.eval w.2)).penalty q cutoff : ℝ) =
      (G.D : ℝ)*((w.2.value ((G.p:ℝ)/(G.D:ℝ))-w.1.value ((G.p:ℝ)/(G.D:ℝ)))*
        (middleStripMass R q cutoff w : ℝ)) := by
    have ⟨hl,hr⟩ := hwidth w hw
    rw [middle_penalty_scaled G q cutoff w hl hr,hscore w hw]
  rw [Nat.cast_list_sum,List.map_map,← List.sum_map_mul_left]
  apply congrArg List.sum
  exact List.map_congr_left hterm

theorem middleRoomProfile_at_grid {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    (R G : ShortRoomGrid a b) (q : Option ℕ) (cutoff : ℕ) :
    (G.D : ℝ)*middleRoomProfile R q cutoff ((G.p:ℝ)/(G.D:ℝ)) =
      70*(G.D : ℝ)*cutoff+(middleFoldCharge G.p.toNat G.D.toNat q : ℝ)+
        (middleHistogramExcess cutoff (middleSweepBins G.p.toNat G.D.toNat q) : ℝ) := by
  have hk : 140*G.D.toNat/G.p.toNat = roomFloor b 140 := by
    apply Int.ofNat_inj.mp
    push_cast [Int.toNat_of_nonneg G.hD.le,Int.toNat_of_nonneg G.hp.le]
    exact G.floor_frequency hc 140 (by decide)
  have hp := G.hp
  have hD₀ := G.hD
  have hS := middleBasisRate_at_scale G.p.toNat G.D.toNat q (by omega) (by omega)
  rw [hk] at hS
  have hD : (G.D.toNat : ℝ) = (G.D:ℝ) := by exact_mod_cast Int.toNat_of_nonneg G.hD.le
  have hP : (G.p.toNat : ℝ) = (G.p:ℝ) := by exact_mod_cast Int.toNat_of_nonneg G.hp.le
  rw [hD,hP] at hS
  unfold middleRoomProfile
  rw [mul_add,mul_add,hS,← middle_stripPenalty_mul_grid hc R G]
  ring

theorem middleRoomProfile_nonneg {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    (R : ShortRoomGrid a b) (q : Option ℕ) (cutoff : ℕ)
    {P : ℝ} (hP : P ∈ Set.Icc (endpoint a) (endpoint b)) :
    0 ≤ middleRoomProfile R q cutoff P := by
  have hab : endpoint a < endpoint b := R.freq.1.trans R.freq.2
  have ho {P : ℝ} (hP : P ∈ Set.Ioo (endpoint a) (endpoint b)) :
      0 ≤ middleRoomProfile R q cutoff P := by
    have hK := room_floor_data hc hP (k := 140) (by decide)
    have hB : 0 ≤ middleBasisRate (roomFloor b 140) q P := by
      cases q with
      | none => exact le_rfl
      | some q =>
        apply sum_nonneg
        intro j hj
        have h₁ := (le_div_iff₀ hK.1).1 hK.2.2.1
        have hj' : (j:ℝ) ≤ roomFloor b 140 := by exact_mod_cast (mem_Icc.mp hj).2
        exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hj' hK.1.le).trans h₁)
    unfold middleRoomProfile
    apply add_nonneg (add_nonneg (by positivity) hB)
    apply List.sum_nonneg
    intro t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    have hL := roomStripLabels_eval hc R.hD R.hD R.p2 R.p2 R.hp R.freq R.freq
    have he := hL ▸ List.mem_map_of_mem hw
    have hwR : R.eval w.1 < R.eval w.2 := by
      exact (ShortRoomGrid.short_strip_range R _ _ he).2.1
    have hwR' : w.1.value ((R.p:ℝ)/(R.D:ℝ)) < w.2.value ((R.p:ℝ)/(R.D:ℝ)) := by
      rw [← roomWall_grid_normalized R.p R.D R.hD R.p2,
        ← roomWall_grid_normalized R.p R.D R.hD R.p2]
      exact div_lt_div_of_pos_right (by exact_mod_cast hwR) (by exact_mod_cast R.hD)
    obtain ⟨hx,hy⟩ := roomStripLabels_good b R.p R.D w hw
    exact mul_nonneg (sub_nonneg.mpr ((roomWall_value_lt_iff hc R.freq hP hx hy).1 hwR').le)
      (Nat.cast_nonneg _)
  obtain ⟨u,v,hf⟩ := middleRoomProfile_affine R q cutoff
  have hcont : Continuous (middleRoomProfile R q cutoff) := by
    have hh : middleRoomProfile R q cutoff = (fun P => u*P+v) := funext hf
    rw [hh]
    fun_prop
  have hcl : closure (Set.Ioo (endpoint a) (endpoint b)) ⊆
      (middleRoomProfile R q cutoff) ⁻¹' Set.Ici 0 :=
    closure_minimal (fun _ h => ho h) (isClosed_Ici.preimage hcont)
  rw [closure_Ioo hab.ne] at hcl
  exact hcl hP

end OddZetaFour.G46.Arithmetic
