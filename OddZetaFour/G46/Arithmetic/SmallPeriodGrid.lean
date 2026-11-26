import OddZetaFour.G46.Arithmetic.SmallPeriodicProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Exact quadrature for the centered G46 period. Adapted from B40a's
periodic grid and prime integral modules (MIT). -/

noncomputable section

open Set MeasureTheory Finset

namespace OddZetaFour.G46.Arithmetic

private theorem small_grid_floor (e : ℤ) (n p j : ℕ) (hp : 0 < p) {u : ℝ}
    (hu : u ∈ Ioc ((j : ℝ)/p) (((j : ℝ)+1)/p)) :
    ⌊(e : ℝ)*((n : ℝ)/p)-u⌋ = (e*(n : ℤ)-((j : ℤ)+1))/(p : ℤ) := by
  let m := e*(n : ℤ)-((j : ℤ)+1)
  let k := m/(p : ℤ)
  have hpz : 0 < (p : ℤ) := by exact_mod_cast hp
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have h1 : k*(p : ℤ) ≤ m := Int.ediv_mul_le m hpz.ne'
  have h2 : m+1 ≤ (k+1)*(p : ℤ) := Int.add_one_le_of_lt (Int.lt_ediv_add_one_mul_self m hpz)
  have h1r : (k : ℝ)*(p : ℝ) ≤ (e : ℝ)*n-((j : ℝ)+1) := by exact_mod_cast h1
  have h2r : (e : ℝ)*n-((j : ℝ)+1)+1 ≤ ((k : ℝ)+1)*p := by exact_mod_cast h2
  have hl := (div_lt_iff₀ hpR).mp hu.1
  have hr := (le_div_iff₀ hpR).mp hu.2
  apply Int.floor_eq_iff.mpr
  rw [show (e : ℝ)*((n : ℝ)/p)-u = ((e : ℝ)*n-u*p)/p by field_simp]
  exact ⟨(le_div_iff₀ hpR).mpr (by linarith), (div_lt_iff₀ hpR).mpr (by linarith)⟩

theorem smallPeriodicScore_on_grid_cell (n p j : ℕ) (hp : 0 < p) {u : ℝ}
    (hu : u ∈ Ioc ((j : ℝ)/p) (((j : ℝ)+1)/p)) :
    smallPeriodicScore ((n : ℝ)/p) u = smallPeriodicScore ((n : ℝ)/p) (((j : ℝ)+1)/p) := by
  have hright : (((j : ℝ)+1)/p) ∈ Ioc ((j : ℝ)/p) (((j : ℝ)+1)/p) :=
    ⟨div_lt_div_of_pos_right (by linarith) (by exact_mod_cast hp), le_rfl⟩
  have h (e : ℤ) := (small_grid_floor e n p j hp hu).trans (small_grid_floor e n p j hp hright).symm
  unfold smallPeriodicScore smallPeriodicRaw periodicDiscrepancy
  simp only [h]

theorem small_period_grid_integral (n p m : ℕ) (hp : 0 < p) (F : ℤ → ℝ) :
    (∑ j ∈ range m, F (smallPeriodicScore ((n : ℝ)/p) (((j : ℝ)+1)/p))) =
      (p : ℝ) * ∫ u in 0..((m : ℝ)/p), F (smallPeriodicScore ((n : ℝ)/p) u) := by
  let x (i : ℕ) : ℝ := i/p
  let g (u : ℝ) := F (smallPeriodicScore ((n : ℝ)/p) u)
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hx (j : ℕ) : x (j+1) = ((j : ℝ)+1)/p := by simp [x]
  have hab (j : ℕ) : x j ≤ x (j+1) := by
    rw [hx]
    exact div_le_div_of_nonneg_right (by linarith) hpR.le
  have cell (j : ℕ) : EqOn g (fun _ => g (x (j+1))) (Ioo (x j) (x (j+1))) := by
    intro u hu
    dsimp [g]
    rw [hx]
    apply congrArg F
    apply smallPeriodicScore_on_grid_cell n p j hp
    exact ⟨hu.1, by rw [←hx]; exact hu.2.le⟩
  have integrable (j : ℕ) : IntervalIntegrable g volume (x j) (x (j+1)) := by
    apply (intervalIntegrable_congr_uIoo (uIoo_of_le (hab j) ▸ cell j)).mpr
    exact intervalIntegrable_const
  have eq (j : ℕ) : (∫ u in x j..x (j+1), g u) = g (x (j+1))/p := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (hab j) (cell j),
      intervalIntegral.integral_const, smul_eq_mul, hx]
    dsimp [x]
    ring
  have H := intervalIntegral.sum_integral_adjacent_intervals (n:=m)
    (fun j _ => integrable j)
  simp_rw [eq] at H
  rw [← sum_div, show x 0 = 0 by simp [x]] at H
  simp only [hx] at H
  change _ = (p : ℝ)*(∫ u in 0..x m, g u)
  rw [←H, mul_div_cancel₀ _ hpR.ne']

private theorem small_reflect_quotient (v p : ℤ) (hp : 0 < p) :
    (-v-1-p)/p = -2-v/p := by
  apply (Int.ediv_eq_iff_of_pos hp).mpr
  have h₁ := Int.ediv_mul_le v hp.ne'
  have h₂ := Int.lt_ediv_add_one_mul_self v hp
  constructor <;> nlinarith

private theorem small_reflected_discrepancy (a b z : ℤ) (n p : ℕ) (hp : 0 < p) :
    periodicDiscrepancy a b ((n : ℝ)/p) ((((p : ℤ)+1-z : ℤ) : ℝ)/p) =
    periodicDiscrepancy (-b) (-a) ((n : ℝ)/p) ((z : ℝ)/p) := by
  have hf (e x : ℤ) :
      ⌊(e : ℝ)*((n : ℝ)/p)-(x : ℝ)/p⌋ = (e*n-x)/(p : ℤ) := by
    have he : (e : ℝ)*((n : ℝ)/p)-(x : ℝ)/p = ((e*n-x : ℤ) : ℝ)/p := by
      rw [← mul_div_assoc, ← sub_div]
      push_cast
      ring
    rw [he, Int.floor_div_natCast, Int.floor_intCast]
  have H (e : ℤ) : (e*n-((p : ℤ)+1-z))/(p : ℤ) = -2-((-e)*n-z)/(p : ℤ) := by
    rw [← small_reflect_quotient _ _ (by exact_mod_cast hp : 0 < (p : ℤ))]
    congr 1
    ring
  unfold periodicDiscrepancy
  simp only [hf, H, show -a - -b = b-a by ring]
  ring

theorem smallPeriodicScore_reflected_sample (n p j : ℕ) (hp : 0 < p) (hj : j < p) :
    smallPeriodicScore ((n : ℝ)/p) ((((p-1-j : ℕ) : ℝ)+1)/p) =
    smallPeriodicScore ((n : ℝ)/p) (((j : ℝ)+1)/p) := by
  let z : ℤ := (j : ℤ)+1
  have hz : (z : ℝ) = (j : ℝ)+1 := by simp [z]
  have he : (((p-1-j : ℕ) : ℝ)+1) = (((p : ℤ)+1-z : ℤ) : ℝ) := by
    dsimp [z]
    push_cast [Nat.cast_sub (show j ≤ p-1 by omega), Nat.cast_sub (show 1 ≤ p by omega)]
    ring
  rw [he, ← hz]
  unfold smallPeriodicScore smallPeriodicRaw
  simp only [small_reflected_discrepancy _ _ _ _ _ hp, neg_neg, add_comm]

private theorem small_sum_first_half_le (g : ℕ → ℝ) (p : ℕ)
    (hg : ∀ j, 0 ≤ g j) (hr : ∀ j < p, g (p-1-j) = g j) :
    2*(∑ j ∈ range (p/2), g j) ≤ ∑ j ∈ range p, g j := by
  let d := p/2
  have hd : d ≤ p-d := by dsimp [d]; omega
  have hdp : p-d+d = p := by dsimp [d]; omega
  have hmid : (∑ j ∈ range d, g ((p-d)+j)) = ∑ j ∈ range d, g j := by
    calc
      _ = ∑ j ∈ range d, g (d-1-j) := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        have harg : p-1-(d-1-j) = (p-d)+j := by omega
        rw [← harg, hr _ (by omega)]
      _ = _ := sum_range_reflect g d
  have hh := sum_range_add g (p-d) d
  rw [hdp,hmid] at hh
  have hpre := sum_le_sum_of_subset_of_nonneg (range_mono hd)
    (fun j _ _ => hg j)
  change 2*(∑ j ∈ range d, g j) ≤ _
  linarith only [hh,hpre]

/-- The reflected samples bound the positive-radius sum by half the
exact whole-period quadrature. Center and wall corrections are separate. -/
theorem small_positive_grid_le_integral (n p : ℕ) (hp : 0 < p) (F : ℤ → ℝ)
    (hF : ∀ v, 0 ≤ F v) :
    (∑ j ∈ range (p/2), F (smallPeriodicScore ((n : ℝ)/p) (((j : ℝ)+1)/p))) ≤
      (p : ℝ)/2 * ∫ u in (0 : ℝ)..1, F (smallPeriodicScore ((n : ℝ)/p) u) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h := small_sum_first_half_le
    (fun j => F (smallPeriodicScore ((n : ℝ)/p) (((j : ℝ)+1)/p))) p
    (fun _ => hF _) (fun j hj => congrArg F (smallPeriodicScore_reflected_sample n p j hp hj))
  rw [small_period_grid_integral n p p hp F, div_self hpR.ne'] at h
  linarith only [h]

end OddZetaFour.G46.Arithmetic
