import OddZetaFour.G46.Analysis.IntervalSound
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exact range reduction shared by the reference and fast logarithms. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic

structure LogParts where
  e : ℤ
  num : ℤ
  den : ℤ

def initialLogExponent (x : ℤ) : ℤ := (Nat.log2 x.toNat : ℤ) - Nat.log2 unit.toNat

def belowDyadic (x e : ℤ) : Prop :=
  if e < 0 then x*(2:ℤ)^e.natAbs < unit else x < unit*(2:ℤ)^e.natAbs

instance (x e : ℤ) : Decidable (belowDyadic x e) := by unfold belowDyadic; infer_instance

def reduceLog (x : ℤ) : LogParts :=
  let initial := initialLogExponent x
  let e := if belowDyadic x initial then initial-1 else initial
  let power : ℤ := 2^e.natAbs
  if e < 0 then ⟨e,x*power,unit⟩ else ⟨e,x,unit*power⟩

private noncomputable def dyadicMagnitude (e : ℤ) : ℝ :=
  if e < 0 then ((2:ℝ)^e.natAbs)⁻¹ else (2:ℝ)^e.natAbs

private theorem dyadicMagnitude_eq (e : ℤ) : dyadicMagnitude e = (2:ℝ)^e := by
  cases e <;> simp [dyadicMagnitude,zpow_negSucc]

private theorem belowDyadic_iff (x e : ℤ) :
    belowDyadic x e ↔ (x:ℝ)/(unit:ℝ) < (2:ℝ)^e := by
  rw [←dyadicMagnitude_eq]
  unfold belowDyadic dyadicMagnitude
  split_ifs with h
  · rw [inv_eq_one_div,div_lt_div_iff₀ unit_pos (by positivity)]
    simpa only [one_mul,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
      (Int.cast_lt (R := ℝ) (m := x*2^e.natAbs) (n := unit)).symm
  · rw [div_lt_iff₀ unit_pos,mul_comm]
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
      (Int.cast_lt (R := ℝ) (m := x) (n := 2^e.natAbs*unit)).symm

private theorem initialLogExponent_bounds (x : ℤ) (hx : 0 < x) :
    (2:ℝ)^(initialLogExponent x-1) ≤ (x:ℝ)/unit ∧
      (x:ℝ)/unit < (2:ℝ)^(initialLogExponent x+1) := by
  let a := x.toNat.log2
  let b := unit.toNat.log2
  let L : ℝ := (2:ℝ)^a
  let U : ℝ := (2:ℝ)^b
  have hX : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.le
  have hD : ((unit.toNat : ℕ) : ℝ) = (unit : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg unit_pos_int.le
  have hxN : x.toNat ≠ 0 := by omega
  have hdN : unit.toNat ≠ 0 := by have := unit_pos_int; omega
  have hlx : L ≤ (x:ℝ) := by
    have h := Nat.log2_self_le hxN
    rw [←hX]
    dsimp [L,a]
    exact_mod_cast h
  have hux : (x:ℝ) < L*2 := by
    have h := (Nat.lt_log2_self (n:=x.toNat))
    rw [pow_succ] at h
    rw [←hX]
    dsimp [L,a]
    exact_mod_cast h
  have hld : U ≤ (unit:ℝ) := by
    have h := Nat.log2_self_le hdN
    rw [←hD]
    dsimp [U,b]
    exact_mod_cast h
  have hud : (unit:ℝ) < U*2 := by
    have h := (Nat.lt_log2_self (n:=unit.toNat))
    rw [pow_succ] at h
    rw [←hD]
    dsimp [U,b]
    exact_mod_cast h
  have hL : 0 < L := by unfold L; positivity
  have hU : 0 < U := by unfold U; positivity
  have he : (2:ℝ)^(initialLogExponent x) = L/U := by
    unfold initialLogExponent
    rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
    simp only [zpow_natCast,L,U,a,b]
  constructor
  · rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),he,zpow_one,div_div]
    exact (div_le_div_of_nonneg_left hL.le unit_pos hud.le).trans
      (div_le_div_of_nonneg_right hlx unit_pos.le)
  · rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),he,zpow_one]
    calc
      _ < L*2/(unit:ℝ) := div_lt_div_of_pos_right hux unit_pos
      _ ≤ L*2/U := div_le_div_of_nonneg_left (by positivity) hU hld
      _ = _ := by ring

theorem reduceLog_sound (x : ℤ) (hx : 0 < x) :
    let r := reduceLog x
    0 < r.den ∧ r.den ≤ r.num ∧ r.num < 2*r.den ∧
      (x:ℝ)/(unit:ℝ) = (2:ℝ)^r.e*((r.num:ℝ)/r.den) := by
  let a := initialLogExponent x
  let e := if belowDyadic x a then a-1 else a
  let X : ℝ := (x:ℝ)/(unit:ℝ)
  obtain ⟨hl,hu⟩ := initialLogExponent_bounds x hx
  have ht : (2:ℝ)^e ≤ X ∧ X < 2*(2:ℝ)^e := by
    dsimp only [e]
    split_ifs with h
    · refine ⟨hl,?_⟩
      have hh := (belowDyadic_iff x a).mp h
      rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
      linarith only [hh]
    · refine ⟨le_of_not_gt (mt (belowDyadic_iff x a).mpr h),?_⟩
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm] at hu
      exact hu
  have order (n d : ℤ) (hd : 0 < d) (heq : X = (2:ℝ)^e*((n:ℝ)/d)) :
      d ≤ n ∧ n < 2*d := by
    have hp := zpow_pos (by norm_num : (0:ℝ)<2) e
    have hdR : (0:ℝ)<d := by exact_mod_cast hd
    rw [heq] at ht
    have h1 : (1:ℝ) ≤ (n:ℝ)/d := by
      apply (mul_le_mul_iff_of_pos_left hp).mp
      simpa only [mul_one] using ht.1
    have h2 : (n:ℝ)/d < 2 := by
      apply (mul_lt_mul_iff_of_pos_left hp).mp
      simpa only [mul_comm (2:ℝ)] using ht.2
    exact ⟨by exact_mod_cast (one_le_div hdR).mp h1,
      by exact_mod_cast (div_lt_iff₀ hdR).mp h2⟩
  change let r := if e < 0 then ⟨e,x*(2:ℤ)^e.natAbs,unit⟩
    else (⟨e,x,unit*(2:ℤ)^e.natAbs⟩ : LogParts)
    0 < r.den ∧ r.den ≤ r.num ∧ r.num < 2*r.den ∧
      X = (2:ℝ)^r.e*((r.num:ℝ)/r.den)
  split_ifs with h
  · have hpow : (2:ℝ)^e = ((2:ℝ)^e.natAbs)⁻¹ := by
      rw [←dyadicMagnitude_eq]; simp only [dyadicMagnitude,ite_eq_left h]
    have heq : X = (2:ℝ)^e*((↑(x*(2:ℤ)^e.natAbs):ℝ)/(unit:ℝ)) := by
      rw [hpow]
      push_cast
      unfold X
      field_simp [unit_pos.ne']
    obtain ⟨h1,h2⟩ := order _ _ unit_pos_int heq
    exact ⟨unit_pos_int,h1,h2,heq⟩
  · have hpow : (2:ℝ)^e = (2:ℝ)^e.natAbs := by
      rw [←dyadicMagnitude_eq]; simp only [dyadicMagnitude,ite_eq_right h]
    have hd : 0 < unit*(2:ℤ)^e.natAbs := mul_pos unit_pos_int (by positivity)
    have heq : X = (2:ℝ)^e*((x:ℝ)/(↑(unit*(2:ℤ)^e.natAbs):ℝ)) := by
      rw [hpow]
      push_cast
      unfold X
      field_simp [unit_pos.ne']
    obtain ⟨h1,h2⟩ := order _ _ hd heq
    exact ⟨hd,h1,h2,heq⟩

end OddZetaFour.G46.Analysis
