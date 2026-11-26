import OddZetaFour.G46.Arithmetic.SmallSlotPointwise
import OddZetaFour.G46.Arithmetic.SmallReciprocalBudget
import Mathlib.MeasureTheory.Function.Floor

/-! Uniform pointwise small-band estimate at a positive prime cutoff. -/

noncomputable section

open Set MeasureTheory Finset

namespace OddZetaFour.G46.Arithmetic

def smallPeriodicF (τ : ℝ) : ℝ := ∫ u in (0 : ℝ)..1, (smallPeriodicScore τ u : ℝ)

def smallPeriodicG (τ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, ((((smallPeriodicScore τ u).toNat-1)^2/4 : ℕ) : ℝ)

theorem smallPeriodicF_add_int (τ : ℝ) (k : ℤ) : smallPeriodicF (τ+k) = smallPeriodicF τ := by
  simp [smallPeriodicF, smallPeriodicScore_add_int]

theorem smallPeriodicG_add_int (τ : ℝ) (k : ℤ) : smallPeriodicG (τ+k) = smallPeriodicG τ := by
  simp [smallPeriodicG, smallPeriodicScore_add_int]

private theorem small_moment_integrable (τ : ℝ) (F : ℤ → ℝ) :
    IntervalIntegrable (fun u => F (smallPeriodicScore τ u)) volume 0 1 := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr
  apply Measure.integrableOn_of_bounded (M:=∑ j ∈ range 15, |F (j : ℤ)|) (measure_Ioc_lt_top.ne)
  · have hm : Measurable (fun u => smallPeriodicScore τ u) := by
      unfold smallPeriodicScore smallPeriodicRaw periodicDiscrepancy
      fun_prop
    exact ((measurable_of_countable (f:=F)).comp hm).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro u
    let s := smallPeriodicScore τ u
    have hs := smallPeriodicScore_bounds τ u
    have hm : s.toNat ∈ range 15 := mem_range.mpr (by dsimp [s]; omega)
    have hh := single_le_sum (f:=fun j : ℕ => |F (j : ℤ)|)
      (fun j _ => abs_nonneg _) hm
    simpa only [Int.toNat_of_nonneg hs.1, Real.norm_eq_abs, s] using hh

theorem smallPeriodicF_nonneg (τ : ℝ) : 0 ≤ smallPeriodicF τ := by
  unfold smallPeriodicF
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro u _
  exact_mod_cast (smallPeriodicScore_bounds τ u).1

theorem smallPeriodicG_nonneg (τ : ℝ) : 0 ≤ smallPeriodicG τ := by
  unfold smallPeriodicG
  exact intervalIntegral.integral_nonneg (by norm_num) (fun u _ => Nat.cast_nonneg _)

def smallPointwiseError (K : ℕ) : ℝ :=
  31*(smallWallSlotError (140*K) : ℝ) + 10*(23*(K : ℝ)+1)*(24+2*(140*K : ℝ))

theorem smallActual_le_periodicProfile (n p K : ℕ) [Fact p.Prime] (hn : 0 < n)
    (hp : 2 < p) (hsq : 140*n < p^2) (hK : n ≤ p*K) :
    signedPrimeExponent n p ≤
      (n : ℝ)*reciprocalTileMajorant smallPeriodicF smallPeriodicG 0 ((p : ℝ)/n) +
      smallPointwiseError K := by
  let τ := (n : ℝ)/p
  let q := 140*n/p
  have hpR : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hqN : q*p ≤ 140*n := Nat.div_mul_le_self _ _
  have hq : (q : ℝ)*(p : ℝ) ≤ 140*n := by exact_mod_cast hqN
  have hqK : q ≤ 140*K := by
    apply Nat.div_le_of_le_mul
    nlinarith only [Nat.mul_le_mul_left 140 hK]
  have h23K : 23*n/p ≤ 23*K := by
    apply Nat.div_le_of_le_mul
    nlinarith only [Nat.mul_le_mul_left 23 hK]
  have henv (u : ℝ) :
      (smallSlotEnvelope q (smallPeriodicScore τ u).toNat : ℝ) =
      ((q : ℝ)+1)*(smallPeriodicScore τ u : ℝ) +
        ((((smallPeriodicScore τ u).toNat-1)^2/4 : ℕ) : ℝ) := by
    have ht : ((smallPeriodicScore τ u).toNat : ℝ) = (smallPeriodicScore τ u : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (smallPeriodicScore_bounds τ u).1
    simp only [smallSlotEnvelope,Nat.cast_add,Nat.cast_mul,Nat.cast_one,ht]
  have hbase := smallActual_le_integral_with_walls n p hp hsq
  change signedPrimeExponent n p ≤ (p : ℝ)/2 *
    (∫ u in (0 : ℝ)..1, (smallSlotEnvelope q (smallPeriodicScore τ u).toNat : ℝ)) + _ + _ at hbase
  simp_rw [henv] at hbase
  have hF := small_moment_integrable τ (fun v => (v : ℝ))
  have hG := small_moment_integrable τ (fun v => (((v.toNat-1)^2/4 : ℕ) : ℝ))
  rw [intervalIntegral.integral_add (hF.const_mul _) hG,intervalIntegral.integral_const_mul] at hbase
  change signedPrimeExponent n p ≤ (p : ℝ)/2 * (((q : ℝ)+1)*smallPeriodicF τ+smallPeriodicG τ) + _ + _ at hbase
  have hF0 := smallPeriodicF_nonneg τ
  have hc := mul_le_mul_of_nonneg_right hq hF0
  have h1 : (smallWallSlotError q : ℝ) ≤ smallWallSlotError (140*K) := by
    exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right 24 (Nat.succ_le_succ hqK)) 133
  have h2 : ((23*n/p+1 : ℕ) : ℝ) ≤ 23*(K : ℝ)+1 := by
    exact_mod_cast Nat.succ_le_succ h23K
  have h3 : (24+2*(q : ℝ)) ≤ 24+2*(140*K : ℝ) := by
    have hqK' : (q : ℝ) ≤ 140*K := by exact_mod_cast hqK
    linarith only [hqK']
  have h4 := mul_le_mul h2 h3 (by positivity : (0 : ℝ) ≤ 24+2*(q : ℝ))
    (by positivity : (0 : ℝ) ≤ 23*(K : ℝ)+1)
  unfold reciprocalTileMajorant smallPointwiseError
  have harg : (1:ℝ)/((p : ℝ)/n)-(0:ℕ) = τ := by simp [τ]
  rw [harg]
  have hm : (n : ℝ)*((p : ℝ)/n) = (p : ℝ) := by field_simp
  nlinarith only [hbase,hc,h1,h4, congrArg (fun s : ℝ => s*(smallPeriodicF τ+smallPeriodicG τ)) hm]

end OddZetaFour.G46.Arithmetic
