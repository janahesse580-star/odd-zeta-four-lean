import OddZetaFour.G46.Arithmetic.FixedGeometryCounts
import OddZetaFour.G46.Arithmetic.MiddleSweepPenalty

/-! Away from a folded wall, a signed jump of the integer sweep is the
change of a genuine half-open residue count. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate (hits countZeros endpoints)

open private insertWall pushEndpoint sweepStart radii zeroEndpoints Wall SweepStart
  Wall.mk Wall.point Wall.poleJump Wall.zeroJump
  SweepStart.mk SweepStart.poles SweepStart.roots SweepStart.walls
  from OddZetaFour.G46.Certificate.FastMiddle

/-- Folded remainder interpreted as a single jump of a symmetric count. -/
def middleJump (p s : ℤ) : ℤ :=
  if s < p-s then -1 else if p-s < s then 1 else 0

theorem hits_symmetric_eq_folded_jump (p R x : ℤ) (hp : 0 < p)
    (hx : 0 < x) (hx2 : 2*x < p) (hoff : x ≠ min (R%p) (p-R%p)) :
    hits (-R) R x p =
      2*(R/p)+1+(if min (R%p) (p-R%p) < x then middleJump p (R%p) else 0) := by
  let q := R/p
  let s := R%p
  have hs₀ : 0 ≤ s := Int.emod_nonneg _ hp.ne'
  have hs₁ : s < p := Int.emod_lt_of_pos _ hp
  have hq : R = q*p+s := by
    have hh := Int.emod_add_ediv_mul R p
    change s+q*p = R at hh
    linarith only [hh]
  have h₁ : (R-x)/p = if x ≤ s then q else q-1 := by
    split_ifs with h
    · apply (Int.ediv_eq_iff_of_pos hp).mpr
      constructor <;> nlinarith only [hq,h,hx,hs₁]
    · apply (Int.ediv_eq_iff_of_pos hp).mpr
      constructor <;> nlinarith only [hq,h,hx2,hs₀,hp]
  have h₂ : (-R-x)/p = if s+x ≤ p then -q-1 else -q-2 := by
    split_ifs with h
    · apply (Int.ediv_eq_iff_of_pos hp).mpr
      constructor <;> nlinarith only [hq,h,hx,hs₀]
    · apply (Int.ediv_eq_iff_of_pos hp).mpr
      constructor <;> nlinarith only [hq,h,hx2,hs₁,hp]
  unfold hits
  rw [h₁,h₂]
  change _ = 2*q+1+(if min s (p-s) < x then middleJump p s else 0)
  change x ≠ min s (p-s) at hoff
  by_cases h : s < p-s
  · have hm := min_eq_left h.le
    rw [hm] at hoff ⊢
    simp only [middleJump,ite_eq_left h]
    split_ifs <;> omega
  · have hm := min_eq_right (le_of_not_gt h)
    rw [hm] at hoff ⊢
    simp only [middleJump,ite_eq_right h]
    split_ifs <;> omega

private def countWallBelow (x : ℤ) (w : Wall) : ℤ × ℤ :=
  if (Wall.point w : ℤ) < x then (Wall.poleJump w,Wall.zeroJump w) else (0,0)

private theorem countWallBelow_insert (x : ℤ) (w : Wall) (ws : List Wall) :
    ((insertWall w ws).map (countWallBelow x)).sum =
      countWallBelow x w + (ws.map (countWallBelow x)).sum := by
  induction ws with
  | nil => simp [insertWall]
  | cons v ws ih =>
    rw [insertWall]
    split_ifs with hlt heq
    · rfl
    · simp only [List.map_cons,List.sum_cons]
      unfold countWallBelow
      simp only [heq]
      split_ifs <;> ext <;> simp <;> ring
    · simp only [List.map_cons,List.sum_cons,ih]
      ac_rfl

private def sweepCountAt (x : ℤ) (s : SweepStart) : ℤ × ℤ :=
  (SweepStart.poles s,SweepStart.roots s)+(List.map (countWallBelow x) (SweepStart.walls s)).sum

private theorem sweepCountAt_initial (p : ℕ) (x : ℤ) :
    sweepCountAt x (SweepStart.mk 0 0 [Wall.mk 0 0 0,Wall.mk (p/2) 0 0]) = (0,0) := by
  simp only [sweepCountAt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  unfold countWallBelow
  split_ifs <;> rfl

private theorem sweepCountAt_push (p d e : ℕ) (x poles roots : ℤ) (s : SweepStart)
    (hp : 0 < p) (hx : 0 < x) (hx2 : 2*x < p)
    (hoff : x ≠ min (((e:ℤ)*d)%(p:ℤ)) ((p:ℤ)-((e:ℤ)*d)%(p:ℤ))) :
    sweepCountAt x (pushEndpoint p d s e poles roots) =
      sweepCountAt x s +
        (poles*hits (-((e:ℤ)*d)) ((e:ℤ)*d) x p,
          roots*(hits (-((e:ℤ)*d)) ((e:ℤ)*d) x p-1)) := by
  have hs : ((e*d%p : ℕ) : ℤ) = ((e:ℤ)*d)%(p:ℤ) := by exact_mod_cast (rfl : e*d%p=e*d%p)
  have hq : ((e*d/p : ℕ) : ℤ) = ((e:ℤ)*d)/(p:ℤ) := by exact_mod_cast (rfl : e*d/p=e*d/p)
  have hm' : e*d%p ≤ p := (Nat.mod_lt _ hp).le
  have hm : (((p-e*d%p : ℕ) : ℤ)) = (p:ℤ)-((e:ℤ)*d)%(p:ℤ) := by
    rw [Nat.cast_sub hm',hs]
  have hh := hits_symmetric_eq_folded_jump (p:ℤ) ((e:ℤ)*d) x (by exact_mod_cast hp) hx hx2 hoff
  unfold sweepCountAt pushEndpoint
  dsimp only
  rw [countWallBelow_insert]
  simp only [countWallBelow,Nat.cast_min,hs,hq,hm]
  rw [hh]
  unfold middleJump
  have hc₁ : e*d%p < p-e*d%p ↔ ((e:ℤ)*d)%(p:ℤ) < (p:ℤ)-((e:ℤ)*d)%(p:ℤ) := by
    rw [← hs, ← Nat.cast_sub hm']
    exact_mod_cast (Iff.rfl : e*d%p < p-e*d%p ↔ e*d%p < p-e*d%p)
  have hc₂ : p-e*d%p < e*d%p ↔ (p:ℤ)-((e:ℤ)*d)%(p:ℤ) < ((e:ℤ)*d)%(p:ℤ) := by
    rw [← hs, ← Nat.cast_sub hm']
    exact_mod_cast (Iff.rfl : p-e*d%p < e*d%p ↔ p-e*d%p < e*d%p)
  simp only [hc₁,hc₂]
  split_ifs <;> ext <;> simp <;> ring

private theorem sweepCountAt_fold {α : Type*} (xs : List α) (e : α → ℕ) (A B : α → ℤ)
    (p d : ℕ) (x : ℤ) (s : SweepStart) (hp : 0 < p) (hx : 0 < x) (hx2 : 2*x < p)
    (hoff : ∀ a ∈ xs, x ≠
      min ((((e a):ℤ)*d)%(p:ℤ)) ((p:ℤ)-(((e a):ℤ)*d)%(p:ℤ))) :
    sweepCountAt x (xs.foldl (fun v a => pushEndpoint p d v (e a) (A a) (B a)) s) =
      sweepCountAt x s + ((xs.map fun a =>
        let H := hits (-(((e a):ℤ)*d)) (((e a):ℤ)*d) x p
        (A a*H,B a*(H-1))).sum) := by
  induction xs generalizing s with
  | nil => simp
  | cons a xs ih =>
    rw [List.foldl_cons, ih _ (fun v hv => hoff v (List.mem_cons_of_mem _ hv)),
      sweepCountAt_push _ _ _ _ _ _ _ hp hx hx2 (hoff a List.mem_cons_self)]
    simp only [List.map_cons,List.sum_cons,add_assoc]

theorem sweepStart_counts_at (p d : ℕ) (x : ℤ) (hp : 0 < p) (hx : 0 < x) (hx2 : 2*x < p)
    (hoff : ∀ e ∈ endpoints, x ≠ min ((e*d)%(p:ℤ)) ((p:ℤ)-(e*d)%(p:ℤ))) :
    sweepCountAt x (sweepStart p d) = (certificatePoleHits x p d,countZeros x p d) := by
  unfold sweepStart
  have hR : ∀ v ∈ radii, ((v.1:ℕ):ℤ) ∈ endpoints := by
    have H : radii.all (fun v => decide (((v.1:ℕ):ℤ) ∈ endpoints)) = true := by decide +kernel
    exact fun v hv => of_decide_eq_true (List.all_eq_true.mp H v hv)
  have hZ : ∀ v ∈ zeroEndpoints, ((v.1:ℕ):ℤ) ∈ endpoints := by
    have H : zeroEndpoints.all (fun v => decide (((v.1:ℕ):ℤ) ∈ endpoints)) = true := by decide +kernel
    exact fun v hv => of_decide_eq_true (List.all_eq_true.mp H v hv)
  rw [sweepCountAt_fold zeroEndpoints Prod.fst (fun _ => 0) Prod.snd _ _ _ _ hp hx hx2
    (fun a ha => hoff _ (hZ a ha)),
    sweepCountAt_fold radii Prod.fst Prod.snd (fun _ => 0) _ _ _ _ hp hx hx2 (fun a ha => hoff _ (hR a ha)),
    sweepCountAt_initial]
  ext <;>
    norm_num [radii,zeroEndpoints,certificatePoleHits,Certificate.radii,countZeros,
      Certificate.zeroBands,hits] <;> ring

end OddZetaFour.G46.Arithmetic
