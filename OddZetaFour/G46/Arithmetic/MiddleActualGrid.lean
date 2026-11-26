import OddZetaFour.G46.Arithmetic.MiddleSweepGeometry
import OddZetaFour.G46.Arithmetic.MiddleSlotGrid
import OddZetaFour.G46.Arithmetic.RoomAffineOrder
import OddZetaFour.G46.Arithmetic.ShortStripConstancy

/-! Quadrature of the actual middle slot costs by the frozen sweep. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate (hits countZeros endpoints)
open Finset OddZetaSix

open private baseScore radii zeros from OddZetaFour.G46.Certificate.FastMiddle
open private short_foldl_congr shortStrip_ediv short_endpoints_signed
  short_radii_endpoints short_zeroBands_endpoints from OddZetaFour.G46.Arithmetic.ShortStripConstancy
open private neg_mem_signedRoomWalls from OddZetaFour.G46.Arithmetic.RoomAffineOrder

attribute [local irreducible] middleProfileStrips middleSweepBins

set_option maxHeartbeats 100000

private theorem middle_fold_addr (p d e : ℤ) (hp : 0 < p) :
    min ((e*d)%p) (p-(e*d)%p) = min ((e*d)%p) ((-e*d)%p) := by
  rw [show -e*d = -(e*d) by ring,Int.neg_emod,Int.natAbs_of_nonneg hp.le]
  split_ifs <;> omega

private theorem middlePoleHits_scaled (n p : ℕ) (hp : 0 < p) (x : ℤ) :
    certificatePoleHits (4*x) (4*p) (4*n) = certificatePoleHits x p n := by
  unfold certificatePoleHits
  apply short_foldl_congr
  intro s v _
  unfold hits
  push_cast
  rw [show -(v.1)*(4*(n:ℤ))-4*x = 4*(-(v.1)*(n:ℤ)-x) by ring,
    show v.1*(4*(n:ℤ))-4*x = 4*(v.1*(n:ℤ)-x) by ring]
  simp only [short_ediv_scale_four (p:ℤ) _ (by exact_mod_cast hp)]

private theorem middleZeros_scaled (n p : ℕ) (hp : 0 < p) (x : ℤ) :
    countZeros (4*x) (4*p) (4*n) = countZeros x p n := by
  unfold countZeros
  apply short_foldl_congr
  rintro s ⟨a,b⟩ _
  unfold hits
  dsimp only
  rw [show -a*(4*(n:ℤ))-4*x = 4*(-a*(n:ℤ)-x) by ring,
    show -b*(4*(n:ℤ))-4*x = 4*(-b*(n:ℤ)-x) by ring,
    show a*(4*(n:ℤ))-4*x = 4*(a*(n:ℤ)-x) by ring,
    show b*(4*(n:ℤ))-4*x = 4*(b*(n:ℤ)-x) by ring]
  simp only [short_ediv_scale_four (p:ℤ) _ (by exact_mod_cast hp)]

private theorem middleBaseScore_scaled (n p : ℕ) :
    baseScore (4*p) (4*n) = baseScore p n := by
  have hz (k : ℕ) : k*(4*n)/(4*p)=k*n/p := by
    rw [show k*(4*n) = 4*(k*n) by ring]
    exact Nat.mul_div_mul_left _ _ (by decide : 0 < 4)
  have hr : radii.foldl (fun s (r,m) => s+m*((2*r*(4*n)/(4*p) : ℕ) : ℤ)) 0 =
      radii.foldl (fun s (r,m) => s+m*((2*r*n/p : ℕ) : ℤ)) 0 := by
    apply short_foldl_congr
    rintro s ⟨r,m⟩ _
    dsimp only
    rw [hz]
  have ha : zeros.foldl (fun s (a,b) => s+((b:ℤ)-a)*((4*n:ℕ):ℤ)/((4*p:ℕ):ℤ)) 0 =
      zeros.foldl (fun s (a,b) => s+((b:ℤ)-a)*(n:ℤ)/(p:ℤ)) 0 := by
    apply short_foldl_congr
    rintro s ⟨a,b⟩ _
    dsimp only
    push_cast
    have h (t s : ℤ) : (t*(4*s))/(4*(p:ℤ)) = t*s/(p:ℤ) := by
      by_cases hp : p=0
      · simp [hp]
      · rw [show t*(4*s)=4*(t*s) by ring]
        exact short_ediv_scale_four (p:ℤ) (t*s) (by exact_mod_cast Nat.pos_of_ne_zero hp)
    rw [h]
  unfold baseScore
  rw [hr,ha]

private theorem shortGridWallClasses_superset (n p : ℕ) (hp : 0 < p) :
    radiusWallSet n p hp ⊆ shortGridWallClasses p n := by
  intro r hr
  obtain ⟨e,he,heq⟩ := mem_image.mp hr
  have hd := foldMod_congruence p hp (e*(n:ℤ))
  rw [heq] at hd
  obtain ⟨j,hj⟩ := hd
  have hR : (r.val : ℤ) ≤ (p:ℤ)/2 := by have := r.isLt; omega
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  unfold foldSign at hj
  split_ifs at hj
  · have hshift : 4*(r.val:ℤ) = e*(4*(n:ℤ))+(-j)*(4*(p:ℤ)) := by linarith only [hj]
    exact short_wall_of_shift _ _ _ _ _ (by positivity) (by positivity) (by omega)
      (List.mem_toFinset.mp he) hshift
  · have hshift : 4*(r.val:ℤ) = (-e)*(4*(n:ℤ))+(-j)*(4*(p:ℤ)) := by linarith only [hj]
    have hneg : -e ∈ signedRoomWalls := neg_mem_signedRoomWalls (List.mem_toFinset.mp he)
    exact short_wall_of_shift _ _ _ _ _ (by positivity) (by positivity) (by omega) hneg hshift

private def middleProfileAtStrip (p d : ℕ) (v : ℤ × ℤ) : MiddleProfileStrip :=
  let x := (v.1+v.2)/2
  let m := certificatePoleHits x p d
  ⟨v.1.toNat,v.2.toNat,m.toNat,(4+m-countZeros x p d-baseScore p d).toNat⟩

theorem middleProfileStrips_eq_grid (p n : ℕ) (hp : 0 < p) :
    middleProfileStrips (4*p) (4*n) =
      (shortGridStrips (4*(p:ℤ)) (4*(n:ℤ))).map (middleProfileAtStrip (4*p) (4*n)) := by
  have hP : 0 < (4*p)/2 := by omega
  have ha := middleProfileStrips_addresses (4*p) (4*n) hP
  push_cast at ha
  rw [← ha,List.map_map]
  conv_lhs => rw [← List.map_id (middleProfileStrips (4*p) (4*n))]
  apply List.map_congr_left
  intro t ht
  have hv : ((t.left:ℤ),(t.right:ℤ)) ∈ shortGridStrips (4*(p:ℤ)) (4*(n:ℤ)) := by
    rw [← ha]
    exact List.mem_map.mpr ⟨t,ht,rfl⟩
  have hW := shortGridStrip_window _ _ _ _ (by exact_mod_cast hp) hv
  obtain ⟨hxl,hxr,hoff⟩ := shortGridStrip_interior_data _ _ _ _ (by exact_mod_cast hp) hv
  have hO : ∀ e ∈ endpoints, ((t.left:ℤ)+t.right)/2 ≠
      min ((e*(4*n))%((4*p:ℕ):ℤ)) (((4*p:ℕ):ℤ)-(e*(4*n))%((4*p:ℕ):ℤ)) := by
    push_cast
    intro e he h
    exact hoff _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨e,he,(middle_fold_addr _ _ _ (by positivity)).symm⟩)))
      ⟨by linarith only [h,hxl],by linarith only [h,hxr]⟩
  have hC := middleProfileStrips_counts (4*p) (4*n) hP ht ⟨hxl,hxr⟩
    (hW.1.trans_lt hxl) (by push_cast; linarith only [hW.2.2.1,hxr]) hO
  cases t
  simp only [id, Function.comp_apply, middleProfileAtStrip, Int.toNat_natCast,
    Prod.fst,Prod.snd]
  congr 1
  · exact hC.1
  · exact hC.2

private theorem middlePenalty_strip_constant (p n : ℕ) (hp : 0 < p)
    {v : ℤ×ℤ} (hv : v ∈ shortGridStrips (4*(p:ℤ)) (4*(n:ℤ)))
    {x y : ℤ} (hx : v.1 < x ∧ x < v.2) (hy : v.1 < y ∧ y < v.2)
    (q : Option ℕ) (cutoff : ℕ) :
    middleStripPenalty q cutoff (certificatePoleHits x (4*p) (4*n)).toNat
      (4+certificatePoleHits x (4*p) (4*n)-countZeros x (4*p) (4*n)-baseScore (4*p) (4*n)).toNat =
    middleStripPenalty q cutoff (certificatePoleHits y (4*p) (4*n)).toNat
      (4+certificatePoleHits y (4*p) (4*n)-countZeros y (4*p) (4*n)-baseScore (4*p) (4*n)).toNat := by
  have hP : certificatePoleHits x (4*p) (4*n) = certificatePoleHits y (4*p) (4*n) := by
    unfold certificatePoleHits
    push_cast
    apply short_foldl_congr
    intro s v hv'
    obtain ⟨h₁,h₂⟩ := short_endpoints_signed v.1 (short_radii_endpoints _ hv')
    unfold hits
    rw [shortStrip_ediv _ _ (by exact_mod_cast hp) hv hx hy h₁,
      shortStrip_ediv _ _ (by exact_mod_cast hp) hv hx hy h₂]
  have hZ : countZeros x (4*p) (4*n) = countZeros y (4*p) (4*n) := by
    unfold countZeros
    apply short_foldl_congr
    rintro s ⟨a,b⟩ hv'
    obtain ⟨h₁,h₂⟩ := short_zeroBands_endpoints (a,b) hv'
    unfold hits
    dsimp only at h₁ h₂ ⊢
    rw [shortStrip_ediv _ _ (by exact_mod_cast hp) hv hx hy (short_endpoints_signed _ h₁).1,
      shortStrip_ediv _ _ (by exact_mod_cast hp) hv hx hy (short_endpoints_signed _ h₁).2,
      shortStrip_ediv _ _ (by exact_mod_cast hp) hv hx hy (short_endpoints_signed _ h₂).1,
      shortStrip_ediv _ _ (by exact_mod_cast hp) hv hx hy (short_endpoints_signed _ h₂).2]
  rw [hP,hZ]

theorem middleObservedPenalty_sum_le (n p : ℕ) [Fact p.Prime] (hp : 0 < p) (hp2 : 2 < p)
    (hsq : 46*n < p^2) (hP : n ≤ 2*p) (q : Option ℕ) (cutoff : ℕ) :
    4*(∑ r : Fin (p/2+1), middleObservedPenalty n p hp r q cutoff) ≤
      (middleHistogramExcess cutoff (middleSweepBins (4*p) (4*n) q) : ℤ)+136000000 := by
  let g (v : ℤ×ℤ) : ℤ :=
    (middleStripPenalty q cutoff (middleProfileAtStrip (4*p) (4*n) v).quantity
      (middleProfileAtStrip (4*p) (4*n) v).cost : ℤ)
  have hslot (v : ℤ×ℤ) (hv : v ∈ shortGridStrips (4*(p:ℤ)) (4*(n:ℤ)))
      (r : Fin (p/2+1)) (hr : r ∈ shortGridInterior p v) :
      middleObservedPenalty n p hp r q cutoff ≤ g v := by
    have hr' := (mem_filter.mp hr).2
    obtain ⟨hl,hu,hclear⟩ := shortGridStrip_interior_data _ _ _ _ (by exact_mod_cast hp) hv
    have hrW : r ∉ radiusWallSet n p hp := by
      intro hh
      have hj := shortGridWallClasses_superset n p hp hh
      exact hclear _ (mem_filter.mp hj).2 hr'
    have H := middleObservedPenalty_le_strip_model n p hp hp2 hsq q cutoff r hrW
    unfold g middleProfileAtStrip
    dsimp only
    push_cast
    rw [← middlePenalty_strip_constant p n hp hv hr' ⟨hl,hu⟩]
    rw [middlePoleHits_scaled n p hp, middleZeros_scaled n p hp, middleBaseScore_scaled n p]
    exact H
  have hg := shortGrid_upper p n hp (fun r => middleObservedPenalty n p hp r q cutoff)
    g 2000000 (by decide) (fun _ _ => Int.natCast_nonneg _)
    (fun r _ => middleObservedPenalty_le_wall n p hp hp2 hsq hP q cutoff r) hslot
  have hsum : (((shortGridStrips (4*(p:ℤ)) (4*(n:ℤ))).map
      (fun v => (v.2-v.1)*g v)).sum) =
       (middleHistogramExcess cutoff (middleSweepBins (4*p) (4*n) q) : ℤ) := by
    rw [middleSweepBins_excess_eq_strips,middleProfileStrips_eq_grid p n hp,List.map_map,
      Nat.cast_list_sum,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    obtain ⟨hl,hu,_,_⟩ := shortGridStrip_window _ _ _ _ (by exact_mod_cast hp) hv
    have h₁ : 0 ≤ v.1 := hl
    have h₂ : 0 ≤ v.2 := hl.trans hu.le
    have hs₁ : (v.1.toNat:ℤ) = v.1 := Int.toNat_of_nonneg h₁
    have hs₂ : (v.2.toNat:ℤ) = v.2 := Int.toNat_of_nonneg h₂
    have hu' : v.1.toNat ≤ v.2.toNat := by omega
    simp only [Function.comp_apply,MiddleProfileStrip.penalty,middleProfileAtStrip,Nat.cast_mul,
      Nat.cast_sub hu',hs₁,hs₂,g]
  rw [hsum] at hg
  exact hg

end OddZetaFour.G46.Arithmetic
