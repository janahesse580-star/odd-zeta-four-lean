import OddZetaFour.G46.Arithmetic.FixedGeometryCounts
import OddZetaFour.G46.Arithmetic.FoldedAliasCongruences
import OddZetaFour.G46.Arithmetic.RoomWallOrder

/-! Uniform finite set of radius walls at a given prime. This controls
the closed-interval corrections separately from exceptional frequencies. -/

noncomputable section

open Finset OddZetaSix

namespace OddZetaFour.G46.Arithmetic

/-- Boundary residues of the scaled kernel shell endpoints. -/
def radiusWallSet (n p : ℕ) (hp : 0 < p) : Finset (Fin (p/2+1)) :=
  signedRoomWalls.toFinset.image (fun x => foldMod p hp (x*n))

theorem radiusWallSet_card (n p : ℕ) (hp : 0 < p) :
    (radiusWallSet n p hp).card ≤ 31 := by
  apply card_image_le.trans
  norm_num [signedRoomWalls, Certificate.endpoints]

theorem foldMod_eq_of_modEq {p : ℕ} (hp : 0 < p) {x y : ℤ}
    (h : x ≡ y [ZMOD (p : ℤ)]) : foldMod p hp x = foldMod p hp y := by
  unfold Int.ModEq at h
  unfold foldMod
  simp only [h]

theorem foldMod_representative (p : ℕ) (hp : 0 < p) (r : Fin (p/2+1)) :
    foldMod p hp (r.val : ℤ) = r := by
  have hb : r.val ≤ p/2 := Nat.le_of_lt_succ r.isLt
  have hlt : (r.val : ℤ) < p := by omega
  have hrem : (r.val : ℤ) % (p : ℤ) = r.val := Int.emod_eq_of_lt (by positivity) hlt
  unfold foldMod
  simp only [hrem, Int.toNat_natCast, dite_eq_left hb]

theorem not_modEq_of_not_radiusWall {n p : ℕ} {hp : 0 < p}
    {r : Fin (p/2+1)} (hr : r ∉ radiusWallSet n p hp) {u : ℤ} (hu : u ∈ signedRoomWalls) :
    ¬(u*n ≡ r.val [ZMOD (p : ℤ)]) := by
  intro h
  have he := (foldMod_eq_of_modEq hp h).trans (foldMod_representative p hp r)
  exact hr (mem_image.mpr ⟨u,List.mem_toFinset.mpr hu,he⟩)

private theorem negative_pole_endpoint_mem (b : Fin 10) :
    -((23-offsets b : ℕ) : ℤ) ∈ signedRoomWalls := by
  fin_cases b <;> decide +kernel

private theorem negative_zero_high_mem (b : Fin 5) :
    -zeroRadiusHigh b ∈ signedRoomWalls := by
  fin_cases b <;> decide +kernel

private theorem negative_zero_low_mem (b : Fin 5) :
    -zeroRadiusLow b ∈ signedRoomWalls := by
  fin_cases b <;> decide +kernel

theorem off_radiusWall_pole_count {n p : ℕ} {hp : 0 < p} {r : Fin (p/2+1)}
    (hr : r ∉ radiusWallSet n p hp) :
    poleAliasMultiplicity n p r.val = certificatePoleHits r.val p n := by
  apply poleAliasMultiplicity_eq_certificate_off_walls n p hp
  intro b hb
  apply not_modEq_of_not_radiusWall hr (negative_pole_endpoint_mem b)
  unfold Padic.poleRadius at hb
  push_cast at hb
  convert hb using 1
  ring

theorem off_radiusWall_zero_count {n p : ℕ} {hp : 0 < p} {r : Fin (p/2+1)}
    (hr : r ∉ radiusWallSet n p hp) :
    centeredZeroAliases n p r.val = Certificate.countZeros r.val p n := by
  unfold centeredZeroAliases
  have hsum : (r.val : ℤ)-center n+center n = r.val := sub_add_cancel _ _
  rw [numeratorAliasCount_eq_certificate_off_walls n p hp, hsum]
  · intro b hb
    rw [hsum] at hb
    apply not_modEq_of_not_radiusWall hr (negative_zero_high_mem b)
    apply Int.modEq_iff_dvd.mpr
    simpa only [neg_sub] using (Int.dvd_neg.mpr hb)
  · intro b hb
    rw [hsum] at hb
    apply not_modEq_of_not_radiusWall hr (negative_zero_low_mem b)
    apply Int.modEq_iff_dvd.mpr
    simpa only [neg_sub] using (Int.dvd_neg.mpr hb)

end OddZetaFour.G46.Arithmetic

