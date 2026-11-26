import OddZetaFour.G46.Arithmetic.ShortWindowSummation
import OddZetaFour.G46.Arithmetic.ShortWindowPositiveData

/-! The frozen short-window affine majorants are nonnegative, which deals
with the totalized content at a zero polynomial determinant. -/

noncomputable section

open Filter

namespace OddZetaFour.G46.Arithmetic

open Certificate

theorem shortAffineRate_nonneg (r : ShortRow) (hr : r ∈ shortRows) {P : ℝ}
    (hx : P ∈ Set.Icc (endpoint r.a) (endpoint r.b)) :
    0 ≤ shortAffineRate r P := by
  have hok := (short_check_sound (List.all_eq_true.mp shortWindow_checked r hr)).1
  have hab := (validInterval_sound hok).2.2
  let d : ℝ := ((midpointParts r.a r.b).2 : ℝ)
  let a := endpoint r.a
  let b := endpoint r.b
  have hd : 0 < d := by
    dsimp [d]
    exact_mod_cast midpointParts_pos hok
  have hw : 0 < (b-a)/2 := by dsimp [a,b]; linarith
  let Δ : ℝ := (shortQuarterDifference r : ℝ)
  have hdif : |Δ| ≤ 2 * (shortMidNumerator r : ℝ) := by
    have h := of_decide_eq_true (List.all_eq_true.mp shortNonnegative_checked r hr)
    dsimp [Δ]
    exact_mod_cast h
  have hmid : shortMidRate r = (shortMidNumerator r : ℝ)/d := rfl
  have hslope : shortAffineSlope r * ((b-a)/2) = Δ/(2*d) := by
    dsimp [Δ, d, a, b]
    unfold shortAffineSlope shortQuarterDifference
    rcases h : shortQuarterPoints r with ⟨p₁,p₂⟩
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, d, a, b]
    have hab' : endpoint r.b-endpoint r.a ≠ 0 := sub_ne_zero.mpr hab.ne'
    field_simp
    <;> ring
  have hP : |P-(a+b)/2| ≤ (b-a)/2 := by
    have ha := hx.1
    have hb := hx.2
    dsimp [a,b]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hterm : |shortAffineSlope r * (P-(a+b)/2)| ≤ shortMidRate r := calc
    _ = |shortAffineSlope r| * |P-(a+b)/2| := abs_mul _ _
    _ ≤ |shortAffineSlope r| * ((b-a)/2) := mul_le_mul_of_nonneg_left hP (abs_nonneg _)
    _ = |shortAffineSlope r*((b-a)/2)| := by rw [abs_mul, abs_of_pos hw]
    _ = |Δ|/(2*d) := by rw [hslope, abs_div, abs_of_pos (mul_pos (by norm_num) hd)]
    _ ≤ shortMidRate r := by
      rw [hmid]
      apply (div_le_div_iff₀ (by positivity) hd).2
      nlinarith only [mul_le_mul_of_nonneg_right hdif hd.le]
  have hs : -(shortMidRate r) ≤ shortAffineSlope r * (P-(a+b)/2) :=
    (abs_le.mp hterm).1
  unfold shortAffineRate shortAffineIntercept
  dsimp [a,b] at hs
  nlinarith only [hs]

/-- Only the nonzero determinant requires signed local content estimates. -/
theorem shortWindowPointwise_of_nonzero {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ r ∈ shortRows, ∀ᶠ n : ℕ in atTop, (Hpoly n).det ≠ 0 → ∀ p : ℕ,
      p.Prime → (p : ℝ)/(n : ℝ) ∈ Set.Ioo (endpoint r.a) (endpoint r.b) →
        signedPrimeExponent n p ≤ (n : ℝ)*shortAffineRate r ((p : ℝ)/n)+C) :
    ShortWindowPointwise C := by
  intro r hr
  filter_upwards [h r hr] with n hn
  intro p hp hP
  by_cases hdet : (Hpoly n).det = 0
  · have hrate := shortAffineRate_nonneg r hr ⟨hP.1.le,hP.2.le⟩
    have hz : signedPrimeExponent n p = 0 := by simp [signedPrimeExponent, content, hdet]
    rw [hz]
    positivity
  · exact hn hdet p hp hP

end OddZetaFour.G46.Arithmetic

