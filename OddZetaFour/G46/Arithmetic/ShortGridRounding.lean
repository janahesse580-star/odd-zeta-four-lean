import OddZetaFour.G46.Arithmetic.ShortWindowModel
import OddZetaSix.B40a.Arithmetic.MiddleStripGrid
import Batteries.Tactic.OpenPrivate

/-! The frozen short-room strip sum is an upper lattice quadrature.
Only addresses lying on fold walls incur a bounded separate charge. -/

namespace OddZetaFour.G46.Arithmetic

open Finset
open Certificate
open OddZetaSix.B40a.Cert (insertZ increasingZ adjacent)
open OddZetaSix.B40a.Cert.StripGrid (increasing_spec adjacent_gap cover_adjacent)

open private insertIntWall in segments

private theorem insertIntWall_eq_insertZ (x : ℤ) (xs : List ℤ) :
    insertIntWall x xs = insertZ x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    unfold insertIntWall insertZ
    split_ifs <;> simp_all

theorem segments_eq_sorted_adjacent (xs : List ℤ) :
    segments xs = adjacent (increasingZ xs) := by
  simp only [segments, increasingZ, adjacent, insertIntWall_eq_insertZ, List.drop_one]

def shortGridWalls (p D : ℤ) : List ℤ :=
  0 :: p/2 :: endpoints.map (fun e => min ((e*D)%p) ((-e*D)%p))

def shortGridStrips (p D : ℤ) : List (ℤ × ℤ) :=
  segments (shortGridWalls p D)

private theorem shortRawWall_scaled (p D z : ℤ) (hp : 0 < p)
    (hz : z ∈ shortGridWalls (4*p) (4*D)) :
    0 ≤ z ∧ z ≤ 2*p ∧ (z=2*p ∨ 4∣z) := by
  unfold shortGridWalls at hz
  simp only [List.mem_cons, List.mem_map] at hz
  rcases hz with rfl|he|⟨e,he,rfl⟩
  · exact ⟨le_rfl,by omega,Or.inr (dvd_zero _)⟩
  · have he' : z=2*p := by omega
    rw [he']
    exact ⟨by omega,le_rfl,Or.inl rfl⟩
  · have h1 : (e*(4*D))%(4*p)=4*((e*D)%p) := by
      rw [show e*(4*D)=4*(e*D) by ring,Int.mul_emod_mul_of_pos _ _ (by decide : (0:ℤ)<4)]
    have h2 : (-e*(4*D))%(4*p)=4*((-e*D)%p) := by
      rw [show -e*(4*D)=4*(-e*D) by ring,Int.mul_emod_mul_of_pos _ _ (by decide : (0:ℤ)<4)]
    rw [h1,h2]
    have ha := Int.emod_nonneg (e*D) hp.ne'
    have hb := Int.emod_nonneg (-e*D) hp.ne'
    have hc := Int.emod_lt_of_pos (e*D) hp
    have hfold : min ((e*D)%p) ((-e*D)%p) ≤ p/2 := by
      rw [show -e*D = -(e*D) by ring,Int.neg_emod,Int.natAbs_of_nonneg hp.le]
      split_ifs <;> omega
    rw [← mul_min_of_nonneg _ _ (by decide : (0:ℤ) ≤ 4)]
    exact ⟨by omega,by omega,Or.inr (dvd_mul_right _ _)⟩

theorem shortGridStrip_window (p D a b : ℤ) (hp : 0 < p)
    (hab : (a,b) ∈ shortGridStrips (4*p) (4*D)) :
    0 ≤ a ∧ a < b ∧ b ≤ 2*p ∧ 4 ∣ a := by
  let ws := shortGridWalls (4*p) (4*D)
  have hh := increasing_spec ws
  rw [shortGridStrips,segments_eq_sorted_adjacent] at hab
  obtain ⟨ha,hb,hab,_⟩ := adjacent_gap _ hh.1 hab
  obtain ⟨ha0,_,h4⟩ := shortRawWall_scaled p D a hp ((hh.2.2 a).mp ha)
  obtain ⟨_,hb2,_⟩ := shortRawWall_scaled p D b hp ((hh.2.2 b).mp hb)
  exact ⟨ha0,hab,hb2,h4.resolve_left (by omega)⟩

theorem shortGridStrip_interior_data (p D a b : ℤ) (hp : 0 < p)
    (hab : (a,b) ∈ shortGridStrips (4*p) (4*D)) :
    a < (a+b)/2 ∧ (a+b)/2 < b ∧
      ∀ z ∈ shortGridWalls (4*p) (4*D), ¬(a<z ∧ z<b) := by
  let ws := shortGridWalls (4*p) (4*D)
  have hh := increasing_spec ws
  have hgap := hab
  rw [shortGridStrips,segments_eq_sorted_adjacent] at hgap
  obtain ⟨_,hb,hlt,hbetween⟩ := adjacent_gap _ hh.1 hgap
  obtain ⟨_,_,_,u,hu⟩ := shortGridStrip_window p D a b hp hab
  have hb' := (shortRawWall_scaled p D b hp ((hh.2.2 b).mp hb)).2.2
  have hmid : a < (a+b)/2 ∧ (a+b)/2 < b := by
    rcases hb' with he|⟨v,hv⟩ <;> omega
  exact ⟨hmid.1,hmid.2,fun z hz => hbetween z ((hh.2.2 z).mpr hz)⟩

def shortGridWallClasses (p : ℕ) (D : ℤ) : Finset (Fin (p/2+1)) :=
  univ.filter (fun r => 4*(r.val : ℤ) ∈ shortGridWalls (4*p) (4*D))

theorem shortGridWallClasses_card_le (p : ℕ) (D : ℤ) :
    (shortGridWallClasses p D).card ≤ 17 := by
  have h := card_le_card_of_injOn (s := shortGridWallClasses p D)
    (t := (shortGridWalls (4*p) (4*D)).toFinset) (fun i => 4*(i.val : ℤ))
    (fun i hi => List.mem_toFinset.mpr (mem_filter.mp hi).2)
    (fun i _ j _ e => by
      change 4*(i.val : ℤ) = 4*(j.val : ℤ) at e
      apply Fin.ext
      exact_mod_cast (show (i.val : ℤ) = (j.val : ℤ) by omega))
  exact h.trans ((List.toFinset_card_le _).trans (by simp [shortGridWalls,endpoints]))

theorem shortGrid_cover_off_walls (p : ℕ) (D : ℤ) (hp : 0<p)
    (r : Fin (p/2+1)) (hr : r ∉ shortGridWallClasses p D) :
    ∃ v ∈ shortGridStrips (4*p) (4*D), v.1 < 4*(r.val : ℤ) ∧ 4*(r.val : ℤ) < v.2 := by
  let ws := shortGridWalls (4*p) (4*D)
  let x : ℤ := 4*(r.val : ℤ)
  have hx : x ∉ ws := by simpa [shortGridWallClasses, ws, x] using hr
  have h0 : (0 : ℤ) ∈ ws := by simp [ws,shortGridWalls]
  have hb : 2*(p : ℤ) ∈ ws := by
    unfold ws shortGridWalls
    simp only [List.mem_cons, List.mem_map]
    exact Or.inr (Or.inl (by omega))
  have h0x : 0 < x := by
    have hneq : x ≠ 0 := fun h => hx (h.symm ▸ h0)
    unfold x at *
    omega
  have hxb : x < 2*(p : ℤ) := by
    have hneq : x ≠ 2*(p : ℤ) := fun h => hx (h.symm ▸ hb)
    have hh := r.isLt
    unfold x at *
    omega
  have hh := increasing_spec ws
  rw [shortGridStrips, segments_eq_sorted_adjacent]
  exact cover_adjacent _ hh.1 (fun h => hx ((hh.2.2 x).mp h))
    ⟨0,(hh.2.2 _).mpr h0,h0x⟩ ⟨2*p,(hh.2.2 _).mpr hb,hxb⟩

def shortGridInterior (p : ℕ) (v : ℤ × ℤ) : Finset (Fin (p/2+1)) :=
  univ.filter (fun r => v.1<4*(r.val:ℤ) ∧ 4*(r.val:ℤ)<v.2)

theorem shortGridInterior_card_le (p : ℕ) (D : ℤ) (hp : 0<p)
    (v : ℤ × ℤ) (hv : v ∈ shortGridStrips (4*p) (4*D)) :
    4*((shortGridInterior p v).card : ℤ) ≤ v.2-v.1 := by
  obtain ⟨a,b⟩ := v
  obtain ⟨_,hab,_,m,hm⟩ := shortGridStrip_window p D a b (by exact_mod_cast hp) hv
  have hc := card_le_card_of_injOn (s:=shortGridInterior p (a,b)) (t:=Icc (m+1) ((b-1)/4))
    (fun r => (r.val : ℤ)) (by
      intro r hr
      obtain ⟨hl,hu⟩ := (mem_filter.mp hr).2
      change a < 4*(r.val : ℤ) at hl
      change 4*(r.val : ℤ) < b at hu
      change (r.val : ℤ) ∈ Icc (m+1) ((b-1)/4)
      exact mem_Icc.mpr ⟨by omega,by omega⟩) (by
      intro i _ j _ he
      change (i.val : ℤ) = (j.val : ℤ) at he
      exact Fin.ext (by exact_mod_cast he))
  rw [Int.card_Icc] at hc
  change 4*((shortGridInterior p (a,b)).card : ℤ) ≤ b-a
  omega

private theorem one_charge_le_list {α : Type*} (xs : List α) (g : α → ℤ)
    (hg : ∀ x ∈ xs, 0 ≤ g x) {v : α} (hv : v ∈ xs) :
    g v ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp at hv
  | cons a xs ih =>
    have ha := hg a List.mem_cons_self
    have hx (x) (hx : x ∈ xs) := hg x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hv with rfl|hv
    · have hsum : 0 ≤ (xs.map g).sum := List.sum_nonneg (fun z hz => by
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
        exact hx _ hw)
      omega
    · have h := ih hx hv
      omega

private theorem short_grid_sum_swap {α β : Type*} [Fintype α] (xs : List β) (f : α → β → ℤ) :
    (∑ x : α,(xs.map (f x)).sum) = (xs.map (fun v => ∑ x : α, f x v)).sum := by
  induction xs with
  | nil => simp
  | cons v xs ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

/-- A weighted lattice quadrature on the actual short-window fold walls.
For a nonnegative strip profile, only the at most seventeen wall classes
are charged separately. -/
theorem shortGrid_upper (p : ℕ) (D : ℤ) (hp : 0<p)
    (f : Fin (p/2+1) → ℤ) (g : ℤ × ℤ → ℤ) (M : ℤ) (hM : 0 ≤ M)
    (hg : ∀ v ∈ shortGridStrips (4*p) (4*D), 0 ≤ g v)
    (hfwall : ∀ r ∈ shortGridWallClasses p D, f r ≤ M)
    (hfstrip : ∀ v ∈ shortGridStrips (4*p) (4*D), ∀ r ∈ shortGridInterior p v, f r ≤ g v) :
    4*(∑ r, f r) ≤ (((shortGridStrips (4*p) (4*D)).map
      (fun v => (v.2-v.1)*g v)).sum) + 68*M := by
  classical
  let vs := shortGridStrips (4*p) (4*D)
  let W := shortGridWallClasses p D
  let S := shortGridInterior p
  let F := fun r v => if r ∈ S v then g v else 0
  have hF (r) (v) (hv : v ∈ vs) : 0 ≤ F r v := by
    unfold F
    split_ifs
    · exact hg _ hv
    · exact le_rfl
  have pt (r) : f r ≤ (if r ∈ W then f r else 0) + (vs.map (F r)).sum := by
    by_cases h : r ∈ W
    · rw [ite_eq_left h]
      apply le_add_of_nonneg_right
      apply List.sum_nonneg
      intro x hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
      exact hF r _ hv
    · obtain ⟨v,hv,hlo,hhi⟩ := shortGrid_cover_off_walls p D hp r h
      have hcv : r ∈ S v := mem_filter.mpr ⟨mem_univ _,hlo,hhi⟩
      have hh := one_charge_le_list vs (F r) (hF r) hv
      rw [ite_eq_right h,zero_add]
      exact (hfstrip _ hv _ hcv).trans (by simpa only [F,ite_eq_left hcv] using hh)
  have H := sum_le_sum (s:=univ) (fun r _ => pt r)
  rw [sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,short_grid_sum_swap] at H
  have eq (v) : (∑ r, F r v) = (S v).card*g v := by
    simp [F,←sum_filter]
  simp_rw [eq] at H
  have width (v : ℤ×ℤ) (hv : v ∈ vs) : 4*((S v).card : ℤ) ≤ v.2-v.1 :=
    shortGridInterior_card_le p D hp v hv
  have sumWidth (l : List (ℤ×ℤ)) (hl : ∀ v ∈ l, v ∈ vs) :
      4*(l.map (fun v => (S v).card*g v)).sum ≤ (l.map (fun v => (v.2-v.1)*g v)).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,mul_add,←mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right (width _ (hl _ List.mem_cons_self))
        (hg _ (hl _ List.mem_cons_self))) (ih (fun v hv => hl _ (List.mem_cons_of_mem _ hv)))
  have hwall : (∑ r ∈ W, f r) ≤ 17*M := by
    refine (sum_le_sum (fun r hr => hfwall r hr)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast shortGridWallClasses_card_le p D) hM
  have hwidth := sumWidth vs (fun _ h=>h)
  change 4*(∑ r, f r) ≤ (vs.map (fun v => (v.2-v.1)*g v)).sum+68*M
  omega

private theorem fold_weight_sum (xs : List (ℤ × ℤ)) (g : ℤ × ℤ → ℤ) (a : ℤ) :
    xs.foldl (fun s v => s+(v.2-v.1)*g v) a =
      a + (xs.map (fun v => (v.2-v.1)*g v)).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons v xs ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,add_assoc]

private theorem foldl_add_nonneg {α : Type*} (xs : List α) (f : α → ℤ)
    (hf : ∀ i, 0 ≤ f i) (a : ℤ) (ha : 0 ≤ a) :
    0 ≤ xs.foldl (fun s i => s+f i) a := by
  induction xs generalizing a with
  | nil => exact ha
  | cons i xs ih => exact ih _ (add_nonneg ha (hf i))

theorem shortPenalty_nonnegative (r p D : ℤ) (q : ℕ) (c : ℤ) (iso : Bool) :
    0 ≤ shortPenalty r p D q c iso := by
  unfold shortPenalty
  dsimp only
  split
  · apply le_min
    · apply foldl_add_nonneg
      · intro _
        exact le_max_left _ _
      · exact le_rfl
    · apply foldl_add_nonneg
      · intro _
        exact le_max_left _ _
      · exact le_rfl
  · apply foldl_add_nonneg
    · intro _
      exact le_max_left _ _
    · exact le_rfl

/-- The quadrature's right-hand profile is literally the frozen
`shortNumeratorAt` strip accumulator. -/
theorem shortGrid_upper_penalty (p : ℕ) (D : ℤ) (hp : 0<p)
    (f : Fin (p/2+1) → ℤ) (q : ℕ) (cutoff : ℤ) (isolated : Bool) (M : ℤ) (hM : 0 ≤ M)
    (hfwall : ∀ r ∈ shortGridWallClasses p D, f r ≤ M)
    (hfstrip : ∀ v ∈ shortGridStrips (4*p) (4*D), ∀ r ∈ shortGridInterior p v,
      f r ≤ shortPenalty ((v.1+v.2)/2) (4*p) (4*D) q cutoff isolated) :
    4*(∑ r, f r) ≤ (shortGridStrips (4*p) (4*D)).foldl (fun s v =>
      s+(v.2-v.1)*shortPenalty ((v.1+v.2)/2) (4*p) (4*D) q cutoff isolated) 0+68*M := by
  rw [fold_weight_sum,zero_add]
  exact shortGrid_upper p D hp f _ M hM (fun v _ => shortPenalty_nonnegative _ _ _ _ _ _) hfwall hfstrip

end OddZetaFour.G46.Arithmetic

