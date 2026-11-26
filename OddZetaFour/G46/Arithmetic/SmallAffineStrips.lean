import OddZetaFour.G46.Arithmetic.SmallRoomWalls
import OddZetaFour.G46.Arithmetic.SmallPeriodicProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The score on each open strip between adjacent affine walls
is independent of the inverse-prime frequency within the room. -/

noncomputable section

open Set MeasureTheory

namespace OddZetaFour.G46.Arithmetic

open Certificate

abbrev SmallAffineWall := ℤ × ℤ

def smallWallAt (w : SmallAffineWall) (τ : ℝ) : ℝ := (w.1 : ℝ)*τ+w.2

theorem smallRoom_distinct_wall_values {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t : ℝ} (ht : t ∈ Ioo (endpoint a) (endpoint b)) {e f : ℤ}
    (he : e ∈ signedRoomWalls) (hf : f ∈ signedRoomWalls) (hef : e < f) (i j : ℤ) :
    smallWallAt (e,i) t ≠ smallWallAt (f,j) t := by
  let k := (f-e).toNat
  have hk := smallWallFrequency_of_endpoints he hf hef
  have hcast : (k : ℝ) = (f : ℝ)-e := by
    have h : (k : ℤ) = f-e := Int.toNat_of_nonneg (by omega)
    exact_mod_cast h
  obtain ⟨hlo,hhi⟩ := smallRoomFloor_bounds hc ht hk
  intro h
  have heq : ((i-j : ℤ) : ℝ) = (k : ℝ)*t := by
    rw [hcast, Int.cast_sub, sub_mul]
    unfold smallWallAt at h
    linarith only [h]
  have h1 : (smallRoomFloor a k : ℤ) < i-j := by exact_mod_cast hlo.trans_eq heq.symm
  have h2 : i-j < (smallRoomFloor a k : ℤ)+1 := by exact_mod_cast heq.trans_lt hhi
  omega

theorem smallRoom_wall_lt_transfer {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t u : ℝ} (ht : t ∈ Ioo (endpoint a) (endpoint b)) (hu : u ∈ Ioo (endpoint a) (endpoint b))
    (l r : SmallAffineWall) (hl : l.1 ∈ signedRoomWalls) (hr : r.1 ∈ signedRoomWalls) :
    smallWallAt l t < smallWallAt r t ↔ smallWallAt l u < smallWallAt r u := by
  rcases l with ⟨e,i⟩
  rcases r with ⟨f,j⟩
  rcases lt_trichotomy e f with h | h | h
  · exact (smallRoom_wall_order hc ht hl hr h i j).trans
      (smallRoom_wall_order hc hu hl hr h i j).symm
  · subst f
    simp only [smallWallAt, add_lt_add_iff_left]
  · have h₁ := smallRoom_distinct_wall_values hc ht hr hl h j i
    have h₂ := smallRoom_distinct_wall_values hc hu hr hl h j i
    have hr0 := (smallRoom_wall_order hc ht hr hl h j i).trans
      (smallRoom_wall_order hc hu hr hl h j i).symm
    constructor
    · intro htt
      apply lt_of_le_of_ne _ h₂.symm
      exact le_of_not_gt (fun hU => not_lt_of_ge htt.le (hr0.mpr hU))
    · intro huu
      apply lt_of_le_of_ne _ h₁.symm
      exact le_of_not_gt (fun hT => not_lt_of_ge huu.le (hr0.mp hT))

theorem smallRoom_wall_le_transfer {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t u : ℝ} (ht : t ∈ Ioo (endpoint a) (endpoint b)) (hu : u ∈ Ioo (endpoint a) (endpoint b))
    (l r : SmallAffineWall) (hl : l.1 ∈ signedRoomWalls) (hr : r.1 ∈ signedRoomWalls) :
    smallWallAt l t ≤ smallWallAt r t ↔ smallWallAt l u ≤ smallWallAt r u := by
  simp only [← not_lt]
  exact not_congr (smallRoom_wall_lt_transfer hc ht hu r l hr hl)

def smallWallRep (t₀ : ℝ) (e : ℤ) : SmallAffineWall := (e, -⌊(e : ℝ)*t₀⌋)

theorem smallRoom_wallRep_range {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t u : ℝ} (ht : t ∈ Ioo (endpoint a) (endpoint b)) (hu : u ∈ Ioo (endpoint a) (endpoint b))
    {e : ℤ} (he : e ∈ signedRoomWalls) :
    0 ≤ smallWallAt (smallWallRep t e) u ∧ smallWallAt (smallWallRep t e) u < 1 := by
  have h₀ : ((0 : ℤ),(0 : ℤ)).1 ∈ signedRoomWalls := by decide +kernel
  have h₁ : ((0 : ℤ),(1 : ℤ)).1 ∈ signedRoomWalls := h₀
  have hE : (smallWallRep t e).1 ∈ signedRoomWalls := he
  have ht0 :
      smallWallAt (0,0) t ≤ smallWallAt (smallWallRep t e) t := by
    unfold smallWallAt smallWallRep
    push_cast
    linarith only [Int.floor_le ((e : ℝ)*t)]
  have ht1 : smallWallAt (smallWallRep t e) t < smallWallAt (0,1) t := by
    unfold smallWallAt smallWallRep
    push_cast
    linarith only [Int.lt_floor_add_one ((e : ℝ)*t)]
  have hu0 := (smallRoom_wall_le_transfer hc ht hu _ _ h₀ hE).mp ht0
  have hu1 := (smallRoom_wall_lt_transfer hc ht hu _ _ hE h₁).mp ht1
  constructor
  · simpa only [smallWallAt, Int.cast_zero,zero_mul,zero_add] using hu0
  · simpa only [smallWallAt, Int.cast_zero,Int.cast_one,zero_mul,zero_add] using hu1

private theorem smallRoom_floor_from_wall {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t u : ℝ} (ht : t ∈ Ioo (endpoint a) (endpoint b)) (hu : u ∈ Ioo (endpoint a) (endpoint b))
    {e : ℤ} (he : e ∈ signedRoomWalls) {x : ℝ} (hx : x ∈ Ioo 0 1) :
    ⌊(e : ℝ)*u-x⌋ = if smallWallAt (smallWallRep t e) u < x
      then ⌊(e : ℝ)*t⌋-1 else ⌊(e : ℝ)*t⌋ := by
  obtain ⟨hl,hh⟩ := smallRoom_wallRep_range hc ht hu he
  unfold smallWallAt smallWallRep at hl hh ⊢
  push_cast at hl hh ⊢
  split_ifs with h
  · apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith [hx.1,hx.2]
  · apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith [hx.1,hx.2]

private theorem pole_slope_data (b : Fin 10) :
    -smallPoleRadius b ∈ signedRoomWalls ∧ smallPoleRadius b ∈ signedRoomWalls ∧
    ((smallPoleRadius b-(-smallPoleRadius b)).toNat) ∈ smallWallFrequencies ∧
    (0 : ℤ) ≤ smallPoleRadius b-(-smallPoleRadius b) := by
  fin_cases b <;> decide +kernel

private theorem zero_slope_data (b : Fin 5) :
    zeroRadiusLow b ∈ signedRoomWalls ∧ zeroRadiusHigh b ∈ signedRoomWalls ∧
    -zeroRadiusLow b ∈ signedRoomWalls ∧ -zeroRadiusHigh b ∈ signedRoomWalls ∧
    (zeroRadiusHigh b-zeroRadiusLow b).toNat ∈ smallWallFrequencies ∧
    (0 : ℤ) ≤ zeroRadiusHigh b-zeroRadiusLow b := by
  fin_cases b <;> decide +kernel

/-- The nominal left/right status of each representative wall determines
every floor appearing in the real score, so a transported strip has
constant score. Its geometric width alone depends on frequency. -/
theorem smallPeriodicScore_of_wallCuts {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t u : ℝ} (ht : t ∈ Ioo (endpoint a) (endpoint b)) (hu : u ∈ Ioo (endpoint a) (endpoint b))
    {x y : ℝ} (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1)
    (hcuts : ∀ e ∈ signedRoomWalls,
      smallWallAt (smallWallRep t e) t < x ↔ smallWallAt (smallWallRep t e) u < y) :
    smallPeriodicScore t x = smallPeriodicScore u y := by
  have hf (e : ℤ) (he : e ∈ signedRoomWalls) :
      ⌊(e : ℝ)*t-x⌋ = ⌊(e : ℝ)*u-y⌋ := by
    rw [smallRoom_floor_from_wall hc ht ht he hx,
      smallRoom_floor_from_wall hc ht hu he hy]
    simp only [hcuts e he]
  have hw (e : ℤ) (he : e.toNat ∈ smallWallFrequencies) (hn : 0 ≤ e) :
      ⌊(e : ℝ)*t⌋ = ⌊(e : ℝ)*u⌋ := by
    have heq : (e.toNat : ℝ) = (e : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
    rw [← heq, smallRoomFloor_eq hc ht he, smallRoomFloor_eq hc hu he]
  have hd (A B : ℤ) (ha : A ∈ signedRoomWalls) (hb : B ∈ signedRoomWalls)
      (h : (B-A).toNat ∈ smallWallFrequencies) (hn : 0 ≤ B-A) :
      periodicDiscrepancy A B t x = periodicDiscrepancy A B u y := by
    simp only [periodicDiscrepancy, hf A ha, hf B hb, hw (B-A) h hn]
  have hp (b : Fin 10) :
      periodicDiscrepancy (-smallPoleRadius b) (smallPoleRadius b) t x =
        periodicDiscrepancy (-smallPoleRadius b) (smallPoleRadius b) u y := by
    obtain ⟨h1,h2,h3,h4⟩ := pole_slope_data b
    exact hd _ _ h1 h2 h3 h4
  have hz (b : Fin 5) :
      periodicDiscrepancy (-zeroRadiusHigh b) (-zeroRadiusLow b) t x +
        periodicDiscrepancy (zeroRadiusLow b) (zeroRadiusHigh b) t x =
      periodicDiscrepancy (-zeroRadiusHigh b) (-zeroRadiusLow b) u y +
        periodicDiscrepancy (zeroRadiusLow b) (zeroRadiusHigh b) u y := by
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := zero_slope_data b
    have h : -zeroRadiusLow b-(-zeroRadiusHigh b) = zeroRadiusHigh b-zeroRadiusLow b := by ring
    have hf : (-zeroRadiusLow b-(-zeroRadiusHigh b)).toNat ∈ smallWallFrequencies := by
      simpa only [h] using h5
    have hn : 0 ≤ -zeroRadiusLow b-(-zeroRadiusHigh b) := by simpa only [h] using h6
    rw [hd _ _ h4 h3 hf hn, hd _ _ h1 h2 h5 h6]
  unfold smallPeriodicScore smallPeriodicRaw
  simp only [hp,hz]

/-- The two fixed bounding walls are in the unit period at the reference
frequency, and every representative has only one side of the open strip. -/
structure SmallStripAt (t : ℝ) (l h : SmallAffineWall) : Prop where
  leftSlope : l.1 ∈ signedRoomWalls
  rightSlope : h.1 ∈ signedRoomWalls
  leftInPeriod : 0 ≤ smallWallAt l t
  rightInPeriod : smallWallAt h t ≤ 1
  strict : smallWallAt l t < smallWallAt h t
  noWall : ∀ e ∈ signedRoomWalls,
    smallWallAt (smallWallRep t e) t ≤ smallWallAt l t ∨
      smallWallAt h t ≤ smallWallAt (smallWallRep t e) t

def smallStripScore (t : ℝ) (l h : SmallAffineWall) : ℤ :=
  smallPeriodicScore t ((smallWallAt l t+smallWallAt h t)/2)

theorem smallPeriodicScore_on_affine_strip {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t u : ℝ} (ht : t ∈ Ioo (endpoint a) (endpoint b)) (hu : u ∈ Ioo (endpoint a) (endpoint b))
    {l h : SmallAffineWall} (hs : SmallStripAt t l h) {y : ℝ}
    (hy : y ∈ Ioo (smallWallAt l u) (smallWallAt h u)) :
    smallPeriodicScore u y = smallStripScore t l h := by
  have h₀ : ((0 : ℤ),(0 : ℤ)).1 ∈ signedRoomWalls := by decide +kernel
  have h₁ : ((0 : ℤ),(1 : ℤ)).1 ∈ signedRoomWalls := h₀
  let x := (smallWallAt l t+smallWallAt h t)/2
  have hxl : smallWallAt l t < x := by dsimp only [x]; linarith [hs.strict]
  have hxh : x < smallWallAt h t := by dsimp only [x]; linarith [hs.strict]
  have hL := (smallRoom_wall_le_transfer hc ht hu (0,0) l h₀ hs.leftSlope).mp
    (by simpa [smallWallAt] using hs.leftInPeriod)
  have hH := (smallRoom_wall_le_transfer hc ht hu h (0,1) hs.rightSlope h₁).mp
    (by simpa [smallWallAt] using hs.rightInPeriod)
  have hLy : 0 ≤ smallWallAt l u := by simpa [smallWallAt] using hL
  have hHy : smallWallAt h u ≤ 1 := by simpa [smallWallAt] using hH
  unfold smallStripScore
  apply (smallPeriodicScore_of_wallCuts hc ht hu
    ⟨hs.leftInPeriod.trans_lt hxl,hxh.trans_le hs.rightInPeriod⟩
    ⟨hLy.trans_lt hy.1,hy.2.trans_le hHy⟩ ?_).symm
  intro e he
  have hE : (smallWallRep t e).1 ∈ signedRoomWalls := he
  rcases hs.noWall e he with hleft | hright
  · have hleft' := (smallRoom_wall_le_transfer hc ht hu _ _ hE hs.leftSlope).mp hleft
    exact ⟨fun _ => hleft'.trans_lt hy.1, fun _ => hleft.trans_lt hxl⟩
  · have hright' := (smallRoom_wall_le_transfer hc ht hu _ _ hs.rightSlope hE).mp hright
    exact ⟨fun h => (not_lt_of_ge (hxh.le.trans hright) h).elim, fun h =>
      (not_lt_of_ge (hy.2.le.trans hright') h).elim⟩

/-- A chain of strips starts at its first affine wall and ends at 1. -/
inductive SmallAffineChain (t : ℝ) : SmallAffineWall → List (SmallAffineWall × SmallAffineWall) → Prop
  | nil : SmallAffineChain t (0,1) []
  | cons {l h xs} : SmallStripAt t l h → SmallAffineChain t h xs → SmallAffineChain t l ((l,h)::xs)

def smallAffineMeasure (F : ℤ → ℝ) (t u : ℝ) :
    List (SmallAffineWall × SmallAffineWall) → ℝ
  | [] => 0
  | (l,h)::xs => (smallWallAt h u-smallWallAt l u)*F (smallStripScore t l h) +
    smallAffineMeasure F t u xs

/-- The score integral on a transported room is an affine sum of strip
widths with fixed real weights. -/
theorem smallAffineChain_integral {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t u : ℝ} (ht : t ∈ Ioo (endpoint a) (endpoint b)) (hu : u ∈ Ioo (endpoint a) (endpoint b))
    (F : ℤ → ℝ) {l : SmallAffineWall} {xs : List (SmallAffineWall × SmallAffineWall)}
    (hs : SmallAffineChain t l xs) :
    let f := fun v => F (smallPeriodicScore u v)
    IntervalIntegrable f volume (smallWallAt l u) 1 ∧
      (∫ v in smallWallAt l u..1, f v) = smallAffineMeasure F t u xs := by
  let f := fun v => F (smallPeriodicScore u v)
  induction hs with
  | nil => simp [smallWallAt, smallAffineMeasure]
  | @cons l h xs hw hs ih =>
    let c := F (smallStripScore t l h)
    have hl : smallWallAt l u ≤ smallWallAt h u :=
      ((smallRoom_wall_lt_transfer hc ht hu l h hw.leftSlope hw.rightSlope).mp hw.strict).le
    have heq : EqOn f (fun _ => c) (Ioo (smallWallAt l u) (smallWallAt h u)) := by
      intro y hy
      unfold f c
      rw [smallPeriodicScore_on_affine_strip hc ht hu hw hy]
    have hi : IntervalIntegrable f volume (smallWallAt l u) (smallWallAt h u) :=
      (intervalIntegrable_congr_uIoo (uIoo_of_le hl ▸ heq)).mpr intervalIntegrable_const
    refine ⟨hi.trans ih.1,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi ih.1,
      intervalIntegral.integral_congr_Ioo_of_le hl heq, intervalIntegral.integral_const,
      smul_eq_mul, ih.2]
    rfl

theorem smallAffineMeasure_mean (F : ℤ → ℝ) (t a b : ℝ)
    (xs : List (SmallAffineWall × SmallAffineWall)) :
    (∫ u in a..b, smallAffineMeasure F t u xs) =
      (b-a)*smallAffineMeasure F t ((a+b)/2) xs := by
  have hc (ys : List (SmallAffineWall × SmallAffineWall)) :
      Continuous (fun u => smallAffineMeasure F t u ys) := by
    induction ys with
    | nil => exact continuous_const
    | cons lh ys ih =>
      rcases lh with ⟨l,h⟩
      unfold smallAffineMeasure smallWallAt
      fun_prop
  induction xs with
  | nil => simp [smallAffineMeasure]
  | cons lh xs ih =>
    rcases lh with ⟨l,h⟩
    let A : ℝ := (h.1 : ℝ)-l.1
    let B : ℝ := (h.2 : ℝ)-l.2
    let C := F (smallStripScore t l h)
    have he (u : ℝ) : smallAffineMeasure F t u ((l,h)::xs) =
        (A*C*u+B*C)+smallAffineMeasure F t u xs := by
      rw [smallAffineMeasure]
      unfold smallWallAt A B C
      ring
    simp_rw [he]
    have hcont : Continuous (fun u : ℝ => A*C*u+B*C) := by fun_prop
    rw [intervalIntegral.integral_add (hcont.intervalIntegrable _ _) ((hc xs).intervalIntegrable _ _),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const, smul_eq_mul, ih]
    ring

end OddZetaFour.G46.Arithmetic
