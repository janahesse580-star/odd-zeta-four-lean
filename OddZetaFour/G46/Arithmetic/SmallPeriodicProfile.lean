import OddZetaFour.G46.Arithmetic.AliasCounts
import Mathlib.Algebra.Order.Floor.Ring

/-! Analytic period and elementary symmetric-floor formula behind the G46
small-prime data. These formulas describe the frozen sweep between its
wall locations. -/

noncomputable section

open Finset

namespace OddZetaFour.G46.Arithmetic

def periodicDiscrepancy (a b : ℤ) (τ u : ℝ) : ℤ :=
  ⌊(b : ℝ)*τ-u⌋ - ⌊(a : ℝ)*τ-u⌋ - ⌊((b-a : ℤ) : ℝ)*τ⌋

theorem periodicDiscrepancy_bounds (a b : ℤ) (τ u : ℝ) :
    0 ≤ periodicDiscrepancy a b τ u ∧ periodicDiscrepancy a b τ u ≤ 1 := by
  have h : (b : ℝ)*τ-u = (a : ℝ)*τ-u + (((b-a : ℤ) : ℝ)*τ) := by
    push_cast
    ring
  unfold periodicDiscrepancy
  rw [h]
  have hl := Int.le_floor_add ((a : ℝ)*τ-u) (((b-a : ℤ) : ℝ)*τ)
  have hu := Int.le_floor_add_floor ((a : ℝ)*τ-u) (((b-a : ℤ) : ℝ)*τ)
  omega

theorem periodicDiscrepancy_add_int (a b j : ℤ) (τ u : ℝ) :
    periodicDiscrepancy a b (τ+j) u = periodicDiscrepancy a b τ u := by
  have sh (e : ℤ) :
      (e : ℝ)*(τ+j)-u = (e : ℝ)*τ-u + ((e*j : ℤ) : ℝ) := by
    push_cast
    ring
  have sh' : (((b-a : ℤ) : ℝ) * (τ+j)) =
      (((b-a : ℤ) : ℝ) * τ) + (((b-a)*j : ℤ) : ℝ) := by
    push_cast
    ring
  unfold periodicDiscrepancy
  rw [sh a,sh b,sh',Int.floor_add_intCast,Int.floor_add_intCast,Int.floor_add_intCast]
  ring

def smallPoleRadius (b : Fin 10) : ℤ := 23-(offsets b : ℤ)

/-- First-layer normalized period cost of the ten centered pole intervals
and the five reflected zero pairs. -/
def smallPeriodicRaw (τ u : ℝ) : ℤ :=
  4 + (∑ b : Fin 10, periodicDiscrepancy (-smallPoleRadius b) (smallPoleRadius b) τ u) -
    (∑ b : Fin 5, (periodicDiscrepancy (-zeroRadiusHigh b) (-zeroRadiusLow b) τ u +
      periodicDiscrepancy (zeroRadiusLow b) (zeroRadiusHigh b) τ u))

def smallPeriodicScore (τ u : ℝ) : ℤ := max 0 (smallPeriodicRaw τ u)

theorem smallPeriodicScore_add_int (j : ℤ) (τ u : ℝ) :
    smallPeriodicScore (τ+j) u = smallPeriodicScore τ u := by
  simp only [smallPeriodicScore, smallPeriodicRaw, periodicDiscrepancy_add_int]

theorem smallPeriodicRaw_le (τ u : ℝ) : smallPeriodicRaw τ u ≤ 14 := by
  have hpole : (∑ b : Fin 10, periodicDiscrepancy (-smallPoleRadius b) (smallPoleRadius b) τ u) ≤ 10 := by
    calc
      _ ≤ ∑ _ : Fin 10, (1 : ℤ) := sum_le_sum fun b _ => (periodicDiscrepancy_bounds _ _ _ _).2
      _ = _ := by simp
  have hz : 0 ≤ ∑ b : Fin 5, (periodicDiscrepancy (-zeroRadiusHigh b) (-zeroRadiusLow b) τ u +
      periodicDiscrepancy (zeroRadiusLow b) (zeroRadiusHigh b) τ u) := by
    apply sum_nonneg
    intro b _
    exact add_nonneg (periodicDiscrepancy_bounds _ _ _ _).1 (periodicDiscrepancy_bounds _ _ _ _).1
  unfold smallPeriodicRaw
  omega

theorem smallPeriodicScore_bounds (τ u : ℝ) : 0 ≤ smallPeriodicScore τ u ∧ smallPeriodicScore τ u ≤ 14 := by
  unfold smallPeriodicScore
  exact ⟨le_max_left _ _, max_le (by decide) (smallPeriodicRaw_le _ _)⟩

/-- The symmetric floor count is constant between its two wall residues. At the
first wall the exact count uses a closed inequality. -/
theorem symmetricFloor_eq_with_walls (x u : ℝ) (hu : 0 < u) (hu' : u < 1) :
    let r := x-(⌊x⌋ : ℝ)
    ⌊x-u⌋-⌊-x-u⌋ = 2*⌊x⌋ + (if u≤r then 1 else 0) +
      (if 1-r<u then 1 else 0) := by
  let q := ⌊x⌋
  let r := x-(q : ℝ)
  change ⌊x-u⌋-⌊-x-u⌋ = 2*q + (if u≤r then 1 else 0) + (if 1-r<u then 1 else 0)
  have hr0 : 0 ≤ r := sub_nonneg.mpr (Int.floor_le _)
  have hr1 : r < 1 := by
    dsimp only [r,q]
    linarith only [Int.lt_floor_add_one x]
  have hleft : x-u = (r-u)+(q : ℝ) := by dsimp [r]; ring
  have hright : -x-u = (-r-u)+((-q : ℤ) : ℝ) := by
    dsimp [r]
    push_cast
    ring
  rw [hleft,hright,Int.floor_add_intCast,Int.floor_add_intCast]
  have hl : ⌊r-u⌋ = (if u≤r then (0 : ℤ) else -1) := by
    split_ifs with h
    · apply Int.floor_eq_iff.mpr
      constructor <;> push_cast <;> linarith
    · apply Int.floor_eq_iff.mpr
      constructor <;> push_cast <;> linarith
  have hr : ⌊-r-u⌋ = (if 1-r<u then (-2 : ℤ) else -1) := by
    split_ifs with h
    · apply Int.floor_eq_iff.mpr
      constructor <;> push_cast <;> linarith
    · apply Int.floor_eq_iff.mpr
      constructor <;> push_cast <;> linarith
  rw [hl,hr]
  split_ifs <;> omega

/-- Away from the two walls, both tests agree with the strict endpoint
convention of the finite small-room sweep. -/
theorem symmetricFloor_eq_open (x u : ℝ) (hu : 0<u) (hu' : u<1)
    (hw : u ≠ x-(⌊x⌋ : ℝ)) :
    let r := x-(⌊x⌋ : ℝ)
    ⌊x-u⌋-⌊-x-u⌋ = 2*⌊x⌋ + (if u<r then 1 else 0) +
      (if 1-r<u then 1 else 0) := by
  have h := symmetricFloor_eq_with_walls x u hu hu'
  dsimp only at h ⊢
  rw [h]
  have hle : u ≤ x-(⌊x⌋ : ℝ) ↔ u < x-(⌊x⌋ : ℝ) :=
    ⟨fun h => lt_of_le_of_ne h hw, le_of_lt⟩
  simp only [hle]

end OddZetaFour.G46.Arithmetic
