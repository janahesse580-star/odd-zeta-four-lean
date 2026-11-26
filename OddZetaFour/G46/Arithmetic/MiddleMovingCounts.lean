import OddZetaFour.G46.Arithmetic.ShortRoomPenalty
import OddZetaFour.G46.Arithmetic.FixedGeometryCounts

/-! At corresponding strips of an ordinary middle room, the pole count,
zero count and factorial valuation are constant. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate (Endpt hits countZeros)

open private baseScore radii zeros from OddZetaFour.G46.Certificate.FastMiddle
open private foldl_congr_member signed_endpoint radius_in_endpoints zeroBand_in_endpoints
  from OddZetaFour.G46.Arithmetic.ShortRoomPenalty

theorem middle_baseScore_across_room {a b : Endpt}
    (hc : checkRoomFrequencies a b = true) (G H : ShortRoomGrid a b) :
    baseScore G.p.toNat G.D.toNat = baseScore H.p.toNat H.D.toNat := by
  have hh (j : ℕ) (hj : j ∈ roomFrequencies) :
      (j:ℤ)*G.D/G.p = (j:ℤ)*H.D/H.p := by
    rw [G.floor_frequency hc j hj,H.floor_frequency hc j hj]
  norm_num [baseScore,radii,zeros,max_eq_left G.hD.le,max_eq_left G.hp.le,
    max_eq_left H.hD.le,max_eq_left H.hp.le]
  have h32 : (32:ℤ)*G.D/G.p = (32:ℤ)*H.D/H.p := hh 32 (by decide)
  have h34 : (34:ℤ)*G.D/G.p = (34:ℤ)*H.D/H.p := hh 34 (by decide)
  have h36 : (36:ℤ)*G.D/G.p = (36:ℤ)*H.D/H.p := hh 36 (by decide)
  have h38 : (38:ℤ)*G.D/G.p = (38:ℤ)*H.D/H.p := hh 38 (by decide)
  have h40 : (40:ℤ)*G.D/G.p = (40:ℤ)*H.D/H.p := hh 40 (by decide)
  have h42 : (42:ℤ)*G.D/G.p = (42:ℤ)*H.D/H.p := hh 42 (by decide)
  have h46 : (46:ℤ)*G.D/G.p = (46:ℤ)*H.D/H.p := hh 46 (by decide)
  have h10 : (10:ℤ)*G.D/G.p = (10:ℤ)*H.D/H.p := hh 10 (by decide)
  have h11 : (11:ℤ)*G.D/G.p = (11:ℤ)*H.D/H.p := hh 11 (by decide)
  have h12 : (12:ℤ)*G.D/G.p = (12:ℤ)*H.D/H.p := hh 12 (by decide)
  have h14 : (14:ℤ)*G.D/G.p = (14:ℤ)*H.D/H.p := hh 14 (by decide)
  have h16 : (16:ℤ)*G.D/G.p = (16:ℤ)*H.D/H.p := hh 16 (by decide)
  rw [h32,h34,h36,h38,h40,h42,h46,h10,h11,h12,h14,h16]

theorem middle_foldCounts_across_room {a b : Endpt}
    (hc : checkRoomFrequencies a b = true) (G H : ShortRoomGrid a b) (x y : RoomWall)
    (hx : x.Good) (hy : y.Good) (hG : (G.eval x,G.eval y) ∈ shortGridStrips G.p G.D)
    (hH : (H.eval x,H.eval y) ∈ shortGridStrips H.p H.D) :
    certificatePoleHits (G.sample x y) G.p.toNat G.D.toNat =
      certificatePoleHits (H.sample x y) H.p.toNat H.D.toNat ∧
    countZeros (G.sample x y) G.p G.D = countZeros (H.sample x y) H.p H.D := by
  constructor
  · unfold certificatePoleHits
    simp only [Int.toNat_of_nonneg G.hp.le,Int.toNat_of_nonneg H.hp.le,
      Int.toNat_of_nonneg G.hD.le,Int.toNat_of_nonneg H.hD.le]
    apply foldl_congr_member
    rintro s ⟨v,m⟩ hv
    obtain ⟨ha,hna⟩ := signed_endpoint (radius_in_endpoints hv).1
    unfold hits
    rw [G.sample_ediv_eq hc H x y hx hy hG hH _ ha,
      G.sample_ediv_eq hc H x y hx hy hG hH _ hna]
  · unfold countZeros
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

end OddZetaFour.G46.Arithmetic
