import OddZetaFour.G46.Arithmetic.ShortPointwiseBudget
import OddZetaFour.G46.Arithmetic.ShortWindowPositivity

/-! The short-window pointwise estimate needs only the exact affine
transport of its integer numerator. -/

noncomputable section

open Filter

namespace OddZetaFour.G46.Arithmetic

open Certificate

def ShortNumeratorTransport : Prop :=
  ∀ row ∈ shortRows, ∀ n p : ℕ, 0 < n →
    (p:ℝ)/(n:ℝ) ∈ Set.Ioo (endpoint row.a) (endpoint row.b) →
    (shortNumeratorAt row (4*p) (4*n) : ℝ)/4 = (n:ℝ)*shortAffineRate row ((p:ℝ)/n)

def shortUniformWallCharge : ℤ :=
  17*(shortRows.map (fun r => shortWallPenalty r.q r.cutoff)).sum

private theorem short_list_le_sum {α : Type*} (xs : List α) (f : α → ℤ)
    (h : ∀ x ∈ xs, 0 ≤ f x) {y : α} (hy : y ∈ xs) :
    f y ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases hy
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs (z) (hz : z ∈ xs) := h z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · apply le_add_of_nonneg_right
      apply List.sum_nonneg
      intro z hz
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
      exact hxs a ha
    · exact (ih hxs hy).trans (le_add_of_nonneg_left hx)

private theorem short_wallCharge_bound (row : ShortRow) (hr : row ∈ shortRows) :
    17*shortWallPenalty row.q row.cutoff ≤ shortUniformWallCharge := by
  unfold shortUniformWallCharge
  exact mul_le_mul_of_nonneg_left (short_list_le_sum shortRows
    (fun r => shortWallPenalty r.q r.cutoff) (fun r _ => shortWallPenalty_nonneg _ _) hr)
    (by norm_num)

private theorem short_endpt_num_bounds (row : ShortRow) (hr : row ∈ shortRows) :
    25*row.a.den ≤ row.a.num ∧ row.b.num ≤ 46*row.b.den := by
  have h := List.all_eq_true.mp shortWindow_checked row hr
  simp only [checkShortRow,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.2,h.1.1.1.1.2⟩

theorem shortWindowPointwise_of_numeratorTransport (hT : ShortNumeratorTransport) :
    ShortWindowPointwise (shortUniformWallCharge : ℝ) := by
  intro row hr
  obtain ⟨ha,hb⟩ := short_endpt_num_bounds row hr
  have ok := (short_check_sound (List.all_eq_true.mp shortWindow_checked row hr)).1
  obtain ⟨da,db,_⟩ := validInterval_sound ok
  have da' : (0 : ℝ) < row.a.den := by exact_mod_cast da
  have db' : (0 : ℝ) < row.b.den := by exact_mod_cast db
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  intro p hp hP
  letI : Fact p.Prime := ⟨hp⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha' : 25 ≤ endpoint row.a := by
    unfold endpoint
    exact (le_div_iff₀ da').mpr (by exact_mod_cast ha)
  have hb' : endpoint row.b ≤ 46 := by
    unfold endpoint
    exact (div_le_iff₀ db').mpr (by exact_mod_cast hb)
  have hp25 : 25*n < p := by
    exact_mod_cast (lt_div_iff₀ hn').mp (ha'.trans_lt hP.1)
  have hp46 : p ≤ 46*n := by
    exact_mod_cast (div_le_iff₀ hn').mp (hP.2.le.trans hb')
  have hsq : 140*n < p^2 := by
    have h₁ := Nat.mul_lt_mul_of_pos_right hp25 (show 0 < 6 by decide)
    have h₂ := Nat.mul_le_mul_left p (show 6 ≤ p by omega)
    rw [pow_two]
    omega
  have h31 (hl : 31*row.a.den ≤ row.a.num) : 31*n < p := by
    have hh : 31 ≤ endpoint row.a := by
      unfold endpoint
      exact (le_div_iff₀ da').mpr (by exact_mod_cast hl)
    exact_mod_cast (lt_div_iff₀ hn').mp (hh.trans_lt hP.1)
  have ht := hT row hr n p hn hP
  have hpRate := shortAffineRate_nonneg row hr ⟨hP.1.le,hP.2.le⟩
  have hM : (0 : ℝ) ≤ (shortWallPenalty row.q row.cutoff : ℤ) := by
    exact_mod_cast shortWallPenalty_nonneg row.q row.cutoff
  have hR : 0 ≤ (shortNumeratorAt row (4*p) (4*n) : ℝ)/4 +
      17*(shortWallPenalty row.q row.cutoff : ℝ) := by
    rw [ht]
    exact add_nonneg (mul_nonneg hn'.le hpRate) (mul_nonneg (by norm_num) hM)
  have hQ : 0 ≤ (shortNumeratorAt row (4*p) (4*n) : ℚ)/4 +
      17*(shortWallPenalty row.q row.cutoff : ℚ) := by exact_mod_cast hR
  have hU : 17*(shortWallPenalty row.q row.cutoff : ℝ) ≤ (shortUniformWallCharge:ℝ) := by
    exact_mod_cast short_wallCharge_bound row hr
  calc
    _ ≤ (((shortNumeratorAt row (4*p) (4*n) : ℚ)/4+
        17*(shortWallPenalty row.q row.cutoff : ℚ) : ℚ) : ℝ) :=
      signedPrimeExponent_le_shortNumeratorAt n p hn hp25 hp46 hsq row h31 hQ
    _ = (n:ℝ)*shortAffineRate row ((p:ℝ)/n)+17*(shortWallPenalty row.q row.cutoff : ℝ) := by
      push_cast
      rw [ht]
    _ ≤ (n:ℝ)*shortAffineRate row ((p:ℝ)/n)+(shortUniformWallCharge:ℝ) := by
      linarith only [hU]

end OddZetaFour.G46.Arithmetic
