import OddZetaFour.G46.Arithmetic.MiddleSweepCounts
import OddZetaFour.G46.Arithmetic.ShortGridRounding

/-! The order of the frozen middle sweep is the geometric order of its
deduplicated folded wall addresses. The prefix counts are evaluated at an
arbitrary point inside each strip. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate (hits countZeros endpoints)
open OddZetaSix.B40a.Cert (insertZ increasingZ adjacent)
open OddZetaSix.B40a.Cert.StripGrid (increasing_spec adjacent_gap)

open private insertWall pushEndpoint sweepStart radii zeroEndpoints Wall SweepStart
  Wall.mk Wall.point Wall.poleJump Wall.zeroJump SweepStart.mk SweepStart.poles SweepStart.roots SweepStart.walls
  baseScore from OddZetaFour.G46.Certificate.FastMiddle
open private countWallBelow sweepCountAt from OddZetaFour.G46.Arithmetic.MiddleSweepCounts

private def middleWallAddress (w : Wall) : ℤ := Wall.point w

private theorem middleWallAddresses_insert (w : Wall) (ws : List Wall) :
    (insertWall w ws).map middleWallAddress =
      insertZ (middleWallAddress w) (ws.map middleWallAddress) := by
  induction ws with
  | nil => rfl
  | cons v ws ih =>
    have hc : (Wall.point w : ℤ) < (Wall.point v : ℤ) ↔ Wall.point w < Wall.point v := by
      exact_mod_cast (Iff.rfl : Wall.point w < Wall.point v ↔ Wall.point w < Wall.point v)
    simp only [insertWall, List.map_cons, insertZ, middleWallAddress, hc, Int.natCast_inj]
    split_ifs <;> simp [middleWallAddress, ih]

private def middleFoldedAddress (p d : ℕ) (e : ℤ) : ℤ :=
  min ((e*d)%(p:ℤ)) ((-e*d)%(p:ℤ))

private theorem middleWallAddresses_push (p d e : ℕ) (s : SweepStart) (a b : ℤ) (hp : 0 < p) :
    (SweepStart.walls (pushEndpoint p d s e a b)).map middleWallAddress =
      insertZ (middleFoldedAddress p d e) ((SweepStart.walls s).map middleWallAddress) := by
  unfold pushEndpoint
  rw [middleWallAddresses_insert]
  congr 1
  have hs : ((e*d%p : ℕ) : ℤ) = ((e:ℤ)*d)%(p:ℤ) := by exact_mod_cast (rfl : e*d%p=e*d%p)
  have hm : e*d%p ≤ p := (Nat.mod_lt _ hp).le
  dsimp only [middleWallAddress,middleFoldedAddress]
  simp only [Nat.cast_min,Nat.cast_sub hm,hs]
  rw [show -(e:ℤ)*d = -((e:ℤ)*d) by ring, Int.neg_emod,
    Int.natAbs_of_nonneg (Nat.cast_nonneg p)]
  split_ifs <;> omega

private theorem middleWallAddresses_fold (xs : List (ℕ × ℤ)) (A B : ℤ → ℤ) (p d : ℕ)
    (hp : 0 < p) (s : SweepStart) :
    (SweepStart.walls (xs.foldl (fun s v => pushEndpoint p d s v.1 (A v.2) (B v.2)) s)).map
      middleWallAddress =
    (xs.map (fun v => middleFoldedAddress p d v.1)).foldl (fun s x => insertZ x s)
      ((SweepStart.walls s).map middleWallAddress) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rcases a with ⟨e,k⟩
    rw [List.foldl_cons,ih,List.map_cons,List.foldl_cons,middleWallAddresses_push _ _ _ _ _ _ hp]

set_option maxHeartbeats 160000 in
private theorem middleSweepPoints_eq_grid (p d : ℕ) (hp₂ : 0 < p/2) :
    (SweepStart.walls (sweepStart p d)).map middleWallAddress =
      increasingZ (shortGridWalls (p:ℤ) (d:ℤ)) := by
  have hp : 0 < p := by omega
  let init := SweepStart.mk 0 0 [Wall.mk 0 0 0,Wall.mk (p/2) 0 0]
  let pre := radii.foldl (fun s v => pushEndpoint p d s v.1 v.2 0) init
  let addWall (s : List ℤ) (x : ℤ) := insertZ x s
  let poleAddresses := radii.map (fun v => middleFoldedAddress p d v.1)
  let zeroAddresses := zeroEndpoints.map (fun v => middleFoldedAddress p d v.1)
  have hFold₁ : (SweepStart.walls pre).map middleWallAddress =
      poleAddresses.foldl addWall [0,((p/2:ℕ):ℤ)] :=
    middleWallAddresses_fold radii id (fun _ => 0) p d hp init
  have hFold₂ : (SweepStart.walls (sweepStart p d)).map middleWallAddress =
      zeroAddresses.foldl addWall ((SweepStart.walls pre).map middleWallAddress) :=
    middleWallAddresses_fold zeroEndpoints (fun _ => 0) id p d hp pre
  have he : (radii.map (fun v => (v.1 : ℤ))) ++
      (zeroEndpoints.map (fun v => (v.1 : ℤ))) = endpoints := by decide +kernel
  have hm :
      poleAddresses ++ zeroAddresses = endpoints.map (middleFoldedAddress p d) := by
    unfold poleAddresses zeroAddresses
    rw [← he,List.map_append,List.map_map,List.map_map]
    rfl
  rw [hFold₂,hFold₁,←List.foldl_append,hm]
  have hcast : ((p/2 : ℕ) : ℤ) = (p:ℤ)/2 := by exact_mod_cast (rfl : p/2=p/2)
  have hpos : (0 : ℤ) < (p:ℤ)/2 := hcast ▸ (by exact_mod_cast hp₂)
  have hinit : insertZ ((p:ℤ)/2) (insertZ 0 []) = [0,(p:ℤ)/2] := by
    simp [insertZ,not_lt_of_ge hpos.le,hpos.ne']
  unfold increasingZ shortGridWalls
  rw [List.foldl_cons,List.foldl_cons,hinit]
  simp only [hcast,addWall,middleFoldedAddress] <;> rfl

private theorem middleSweepStrips_addresses (poles cost : ℤ) (ws : List Wall) :
    (middleSweepStrips poles cost ws).map (fun v => ((v.left : ℤ),(v.right : ℤ))) =
      adjacent (ws.map middleWallAddress) := by
  induction ws generalizing poles cost with
  | nil => rfl
  | cons l ws ih =>
    cases ws with
    | nil => rfl
    | cons r ws =>
      simp only [middleSweepStrips,List.map_cons,
        OddZetaSix.B40a.Cert.StripGrid.adj_cons, ih,middleWallAddress]

theorem middleProfileStrips_addresses (p d : ℕ) (hp₂ : 0 < p/2) :
    (middleProfileStrips p d).map (fun v => ((v.left : ℤ),(v.right : ℤ))) =
      shortGridStrips (p:ℤ) (d:ℤ) := by
  unfold middleProfileStrips shortGridStrips
  rw [middleSweepStrips_addresses,middleSweepPoints_eq_grid p d hp₂,segments_eq_sorted_adjacent]

private theorem middleSweepStrips_counts
    (poles cost : ℤ) (ws : List Wall) (hws : (ws.map middleWallAddress).Pairwise (·<·))
    {v : MiddleProfileStrip} (hv : v ∈ middleSweepStrips poles cost ws)
    {x : ℤ} (hx : (v.left : ℤ) < x ∧ x < v.right) :
    let C := (ws.map (countWallBelow x)).sum
    v.quantity = (poles+C.1).toNat ∧ v.cost = (cost+C.1-C.2).toNat := by
  induction ws generalizing poles cost with
  | nil => simp [middleSweepStrips] at hv
  | cons l ws ih =>
    cases ws with
    | nil => simp [middleSweepStrips] at hv
    | cons r ws =>
      have hS : ((r::ws).map middleWallAddress).Pairwise (·<·) :=
        (List.pairwise_cons.mp hws).2
      rw [middleSweepStrips,List.mem_cons] at hv
      change v.quantity = (poles+(countWallBelow x l+((r::ws).map (countWallBelow x)).sum).1).toNat ∧
        v.cost = (cost+(countWallBelow x l+((r::ws).map (countWallBelow x)).sum).1-
          (countWallBelow x l+((r::ws).map (countWallBelow x)).sum).2).toNat
      rcases hv with rfl | hv
      · have hzero : ((List.map (countWallBelow x) (r::ws)).sum) = 0 := by
          apply List.sum_eq_zero
          intro z hz
          obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
          have hxr : x < middleWallAddress r := hx.2
          have hge : x ≤ middleWallAddress a := by
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hxr.le
            · exact hxr.le.trans
                ((List.pairwise_cons.mp hS).1 _ (List.mem_map.mpr ⟨a,ha,rfl⟩)).le
          change x ≤ (Wall.point a : ℤ) at hge
          simp [countWallBelow,ite_eq_right (not_lt_of_ge hge)]
        rw [hzero,add_zero]
        have hl : (Wall.point l : ℤ) < x := hx.1
        simp [countWallBelow,ite_eq_left hl]
      · have hAddr : ((v.left : ℤ),(v.right : ℤ)) ∈ adjacent ((r::ws).map middleWallAddress) := by
          rw [← middleSweepStrips_addresses (poles+Wall.poleJump l)
            (cost+Wall.poleJump l-Wall.zeroJump l)]
          exact List.mem_map.mpr ⟨v,hv,rfl⟩
        have hh := adjacent_gap _ hS hAddr
        have hlt : middleWallAddress l < x :=
          ((List.pairwise_cons.mp hws).1 _ hh.1).trans hx.1
        obtain ⟨hq,hc⟩ := ih _ _ hS hv
        unfold middleWallAddress at hlt
        have hhead : countWallBelow x l = (Wall.poleJump l,Wall.zeroJump l) := ite_eq_left hlt
        rw [hhead]
        rw [hq,hc]
        constructor <;> congr 1 <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

set_option maxHeartbeats 160000 in
theorem middleProfileStrips_counts (p d : ℕ) (hp₂ : 0 < p/2) {v : MiddleProfileStrip}
    (hv : v ∈ middleProfileStrips p d) {x : ℤ}
    (hx : (v.left : ℤ) < x ∧ x < v.right) (hx₀ : 0 < x) (hx₂ : 2*x < p)
    (hoff : ∀ e ∈ endpoints, x ≠ min ((e*d)%(p:ℤ)) ((p:ℤ)-(e*d)%(p:ℤ))) :
    v.quantity = (certificatePoleHits x p d).toNat ∧
    v.cost = (4+certificatePoleHits x p d-countZeros x p d-baseScore p d).toNat := by
  have hS : ((SweepStart.walls (sweepStart p d)).map middleWallAddress).Pairwise (·<·) := by
    rw [middleSweepPoints_eq_grid p d hp₂]
    exact (increasing_spec _).1
  unfold middleProfileStrips at hv
  have H := middleSweepStrips_counts (SweepStart.poles (sweepStart p d))
    (4+SweepStart.poles (sweepStart p d)-SweepStart.roots (sweepStart p d)-baseScore p d)
    (SweepStart.walls (sweepStart p d)) hS hv hx
  have he := sweepStart_counts_at p d x (by omega) hx₀ hx₂ hoff
  unfold sweepCountAt at he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Prod.fst_add,Prod.snd_add] at h₁ h₂
  obtain ⟨hqty,hcost⟩ := H
  constructor
  · rw [hqty, ← h₁]
  · rw [hcost, ← h₁, ← h₂]
    apply congrArg Int.toNat
    abel

end OddZetaFour.G46.Arithmetic
