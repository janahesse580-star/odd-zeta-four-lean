import OddZetaFour.G46.Arithmetic.SmallSweepMeasure
import OddZetaFour.G46.Arithmetic.SmallPeriodicProfile
import Batteries.Tactic.OpenPrivate

/-! Exact agreement of the certificate's event heights with all symmetric
floor contributions in the true small period. -/

noncomputable section

open Set MeasureTheory

namespace OddZetaFour.G46.Arithmetic

open Certificate

open private smallEndpoints insertSmallEvent sweepSmall from OddZetaFour.G46.Certificate.Arithmetic

def smallSweepBase (m D : ℕ) : ℤ :=
  4+((zeroBands.foldl (fun s (a,b) => s+2*((b-a).toNat*m/D)) 0 : ℕ) : ℤ) -
    ((radii.foldl (fun s (r,k) => s+k.toNat*(2*r.toNat*m/D)) 0 : ℕ) : ℤ)

def smallSweepStep (m D : ℕ) (A : ℤ × List (ℕ × ℤ)) (e : ℕ × ℤ) :
    ℤ × List (ℕ × ℤ) :=
  let w := e.1*m
  let q := w/D
  let r := w%D
  let z := A.1+e.2*(2*(q : ℤ))
  if r == 0 then (z,A.2)
  else (z+e.2,insertSmallEvent (D-r) e.2 (insertSmallEvent r (-e.2) A.2))

def smallSweepState (m D : ℕ) : ℤ × List (ℕ × ℤ) :=
  smallEndpoints.foldl (smallSweepStep m D) (smallSweepBase m D,[(D,0)])

theorem smallScores_eq_sweepState (m D : ℕ) :
    smallScores m D = sweepSmall 0 (smallSweepState m D).1 0 0 (smallSweepState m D).2 := by
  rfl

private theorem smallSweepStep_preserves_order (m D : ℕ) (hD : 0 < D)
    (A : ℤ × List (ℕ × ℤ)) (hA : SmallOrderedEvents D 0 A.2) (e : ℕ × ℤ) :
    SmallOrderedEvents D 0 (smallSweepStep m D A e).2 := by
  by_cases hr : e.1*m%D = 0
  · simpa [smallSweepStep,hr] using hA
  · have hne : e.1*m%D ≠ 0 := hr
    have hlt := Nat.mod_lt (e.1*m) hD
    have hI : SmallOrderedEvents D 0
        (insertSmallEvent (D-e.1*m%D) e.2 (insertSmallEvent (e.1*m%D) (-e.2) A.2)) :=
      (hA.insert (Nat.pos_of_ne_zero hne) hlt).insert (by omega) (by omega)
    simpa [smallSweepStep,hr] using hI

theorem smallSweepState_ordered (m D : ℕ) (hD : 0 < D) :
    SmallOrderedEvents D 0 (smallSweepState m D).2 := by
  unfold smallSweepState
  have hfold (xs : List (ℕ × ℤ)) (A : ℤ × List (ℕ × ℤ)) (hA : SmallOrderedEvents D 0 A.2) :
      SmallOrderedEvents D 0 (xs.foldl (smallSweepStep m D) A).2 := by
    induction xs generalizing A with
    | nil => exact hA
    | cons a xs ih =>
      rw [List.foldl_cons]
      exact ih _ (smallSweepStep_preserves_order m D hD A hA a)
  exact hfold _ _ (.last hD)

def smallSymmetricAt (m D e : ℕ) (x : ℝ) : ℤ :=
  2*((e*m/D : ℕ) : ℤ) +
    (if x ≤ ((e*m%D : ℕ) : ℝ) then 1 else 0) +
    (if (D : ℝ)-((e*m%D : ℕ) : ℝ)<x then 1 else 0)

private theorem smallSweepStep_height (m D : ℕ) (hD : 0 < D)
    (A : ℤ × List (ℕ × ℤ)) (e : ℕ × ℤ) {x : ℝ} (hx : x ∈ Ioo 0 (D : ℝ)) :
    (smallSweepStep m D A e).1+smallEventShift x (smallSweepStep m D A e).2 =
      A.1+smallEventShift x A.2+e.2*smallSymmetricAt m D e.1 x := by
  by_cases hr : e.1*m%D = 0
  · simp [smallSweepStep,smallSymmetricAt,hr,not_le_of_gt hx.1,not_lt_of_ge hx.2.le]
    ring
  · have hb : ¬((e.1*m%D) == 0) = true := by simpa using hr
    simp only [smallSweepStep,smallSymmetricAt,ite_eq_right hb]
    have hlt : e.1*m%D ≤ D := (Nat.mod_lt _ hD).le
    rw [smallEventShift_insert, smallEventShift_insert, Nat.cast_sub hlt]
    by_cases h1 : (((e.1*m%D : ℕ) : ℝ)) < x
    · rw [ite_eq_left h1, ite_eq_right (not_le_of_gt h1)]
      by_cases h2 : (D : ℝ)-((e.1*m%D : ℕ) : ℝ) < x <;> simp [h2] <;> ring
    · rw [ite_eq_right h1, ite_eq_left (le_of_not_gt h1)]
      by_cases h2 : (D : ℝ)-((e.1*m%D : ℕ) : ℝ) < x <;> simp [h2] <;> ring

theorem smallSweepState_height (m D : ℕ) (hD : 0 < D) {x : ℝ} (hx : x ∈ Ioo 0 (D : ℝ)) :
    (smallSweepState m D).1+smallEventShift x (smallSweepState m D).2 =
      smallSweepBase m D+(smallEndpoints.map (fun e => e.2*smallSymmetricAt m D e.1 x)).sum := by
  unfold smallSweepState
  have hfold (xs : List (ℕ × ℤ)) (A : ℤ × List (ℕ × ℤ)) :
      (xs.foldl (smallSweepStep m D) A).1+smallEventShift x (xs.foldl (smallSweepStep m D) A).2 =
        A.1+smallEventShift x A.2+(xs.map (fun e => e.2*smallSymmetricAt m D e.1 x)).sum := by
    induction xs generalizing A with
    | nil => simp
    | cons e xs ih =>
      simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih,smallSweepStep_height m D hD A e hx]
      ring
  rw [hfold]
  simp [smallEventShift]

private theorem floor_nat_ratio (M D : ℕ) :
    ⌊(M : ℝ)/(D : ℝ)⌋ = ((M/D : ℕ) : ℤ) := by
  have he : (((M : ℕ) : ℤ) : ℝ) = (M : ℝ) := by simp
  rw [← he, Int.floor_div_natCast, Int.floor_intCast, ← Int.natCast_div]

theorem smallSymmetricAt_eq_floor (m D e : ℕ) (hD : 0 < D) {x : ℝ}
    (hx : x ∈ Ioo 0 (D : ℝ)) :
    smallSymmetricAt m D e x =
      ⌊(e : ℝ)*((m : ℝ)/D)-x/D⌋ - ⌊-(e : ℝ)*((m : ℝ)/D)-x/D⌋ := by
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  let R : ℝ := (e : ℝ)*((m : ℝ)/D)
  have hR : R = ((e*m : ℕ) : ℝ)/D := by dsimp [R]; rw [Nat.cast_mul,mul_div_assoc]
  have hq : ⌊R⌋ = ((e*m/D : ℕ) : ℤ) := by rw [hR, floor_nat_ratio]
  have hshift : R-(⌊R⌋ : ℝ) = ((e*m%D : ℕ) : ℝ)/D := by
    have hmod : ((e*m : ℕ) : ℝ) = (D : ℝ)*((e*m/D : ℕ) : ℝ)+((e*m%D : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod (e*m) D).symm
    rw [hq,Int.cast_natCast,hR]
    field_simp [hDR.ne']
    nlinarith only [hmod]
  have hu₀ := div_pos hx.1 hDR
  have hu₁ : x/(D : ℝ) < 1 := (div_lt_one hDR).mpr hx.2
  have hS := symmetricFloor_eq_with_walls R (x/D) hu₀ hu₁
  dsimp only at hS
  have h1 : x/D ≤ (((e*m%D : ℕ) : ℝ)/D) ↔ x ≤ ((e*m%D : ℕ) : ℝ) :=
    div_le_div_iff_of_pos_right hDR
  have h2 : 1-((e*m%D : ℕ) : ℝ)/D < x/D ↔
      (D : ℝ)-((e*m%D : ℕ) : ℝ)<x := by
    rw [← div_self hDR.ne', ← sub_div, div_lt_div_iff_of_pos_right hDR]
  rw [hshift,hq] at hS
  simpa only [smallSymmetricAt,h1,h2,R,neg_mul] using hS.symm

private theorem small_pole_discrepancy (m D e : ℕ) (hD : 0 < D) {x : ℝ}
    (hx : x ∈ Ioo 0 (D : ℝ)) :
    periodicDiscrepancy (-(e : ℤ)) e ((m : ℝ)/D) (x/D) =
      smallSymmetricAt m D e x - ((2*e*m/D : ℕ) : ℤ) := by
  have he : ((e - -(e : ℤ) : ℤ) : ℝ)*((m : ℝ)/D) = ((2*e*m : ℕ) : ℝ)/D := by
    push_cast
    ring
  unfold periodicDiscrepancy
  simp only [Int.cast_natCast, Int.cast_neg]
  have he' : ((e : ℝ)-(-(e : ℝ)))*((m : ℝ)/D) = ((2*e*m : ℕ) : ℝ)/D := by
    simpa only [Int.cast_sub,Int.cast_neg,Int.cast_natCast] using he
  rw [Int.cast_sub,Int.cast_neg,Int.cast_natCast,he',floor_nat_ratio,
    smallSymmetricAt_eq_floor m D e hD hx]

private theorem small_zero_discrepancy (m D A B : ℕ) (hD : 0 < D) (hle : A ≤ B)
    {x : ℝ} (hx : x ∈ Ioo 0 (D : ℝ)) :
    periodicDiscrepancy (-(B : ℤ)) (-(A : ℤ)) ((m : ℝ)/D) (x/D) +
      periodicDiscrepancy (A : ℤ) B ((m : ℝ)/D) (x/D) =
      smallSymmetricAt m D B x-smallSymmetricAt m D A x-2*((((B-A)*m/D : ℕ) : ℤ)) := by
  have he : ((B : ℝ)-A)*((m : ℝ)/D) = (((B-A)*m : ℕ) : ℝ)/D := by
    push_cast [Nat.cast_sub hle]
    ring
  have hn : -(A : ℝ)-(-(B : ℝ)) = (B : ℝ)-A := by ring
  unfold periodicDiscrepancy
  simp only [Int.cast_sub,Int.cast_natCast,Int.cast_neg,hn,he,floor_nat_ratio]
  rw [smallSymmetricAt_eq_floor m D A hD hx,smallSymmetricAt_eq_floor m D B hD hx]
  ring

/-- The complete event sweep is exactly the signed floor profile at
every interior ordinate, including a wall ordinate with its stated
endpoint convention. -/
theorem smallSweepState_eq_raw (m D : ℕ) (hD : 0 < D) {x : ℝ} (hx : x ∈ Ioo 0 (D : ℝ)) :
    (smallSweepState m D).1+smallEventShift x (smallSweepState m D).2 =
      smallPeriodicRaw ((m : ℝ)/D) (x/D) := by
  rw [smallSweepState_height m D hD hx]
  let R (b : Fin 10) := (smallPoleRadius b).toNat
  let A (b : Fin 5) := (zeroRadiusLow b).toNat
  let B (b : Fin 5) := (zeroRadiusHigh b).toNat
  let s (e : ℕ) := smallSymmetricAt m D e x
  let wP (b : Fin 10) : ℤ := ((2*R b*m/D : ℕ) : ℤ)
  let wZ (b : Fin 5) : ℤ := (((B b-A b)*m/D : ℕ) : ℤ)
  have hR (b : Fin 10) : (R b : ℤ) = smallPoleRadius b := by
    fin_cases b <;> decide +kernel
  have hA (b : Fin 5) : (A b : ℤ) = zeroRadiusLow b := by
    fin_cases b <;> decide +kernel
  have hB (b : Fin 5) : (B b : ℤ) = zeroRadiusHigh b := by
    fin_cases b <;> decide +kernel
  have hn (b : Fin 5) : A b ≤ B b := by fin_cases b <;> decide +kernel
  have hP (b : Fin 10) :
      periodicDiscrepancy (-smallPoleRadius b) (smallPoleRadius b) ((m : ℝ)/D) (x/D) =
      s (R b)-wP b := by
    rw [← hR]
    exact small_pole_discrepancy m D (R b) hD hx
  have hZ (b : Fin 5) :
      periodicDiscrepancy (-zeroRadiusHigh b) (-zeroRadiusLow b) ((m : ℝ)/D) (x/D) +
      periodicDiscrepancy (zeroRadiusLow b) (zeroRadiusHigh b) ((m : ℝ)/D) (x/D) =
      s (B b)-s (A b)-2*wZ b := by
    rw [← hA, ← hB]
    exact small_zero_discrepancy m D (A b) (B b) hD (hn b) hx
  have hbase : smallSweepBase m D = 4+2*(∑ b : Fin 5, wZ b) - (∑ b : Fin 10, wP b) := by
    unfold smallSweepBase wP wZ R A B
    norm_num [radii,zeroBands,Fin.sum_univ_succ,smallPoleRadius,offsets,
      zeroRadiusLow,zeroRadiusHigh,zeroStart,zeroEnd,Matrix.cons_val_zero,Matrix.cons_val_succ]
    push_cast
    ring
  have hsum :
      (smallEndpoints.map (fun e => e.2*smallSymmetricAt m D e.1 x)).sum =
        (∑ b : Fin 10, s (R b)) - (∑ b : Fin 5, (s (B b)-s (A b))) := by
    unfold R A B
    norm_num [smallEndpoints,Fin.sum_univ_succ,smallPoleRadius,offsets,
      zeroRadiusLow,zeroRadiusHigh,zeroStart,zeroEnd,Matrix.cons_val_zero,Matrix.cons_val_succ]
    unfold s
    norm_num [Int.toNat]
    ring
  rw [hbase,hsum]
  unfold smallPeriodicRaw
  simp only [hP,hZ,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

end OddZetaFour.G46.Arithmetic
