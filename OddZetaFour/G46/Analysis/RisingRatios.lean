import OddZetaSix.B40a.Analysis.FiniteBlockRate
noncomputable section
/-! Rising-ratio specialization of the shared B40a finite block estimates. -/
namespace OddZetaFour.G46.Analysis
open Real Finset Polynomial OddZetaSix OddZetaSix.B40a.Cert

def riseRatio (m : ℕ) (q : ℚ) (z : ℂ) := ‖aeval z (rising q m)‖/(m.factorial:ℝ)
def poleRatio (m : ℕ) (q : ℚ) (z : ℂ) := (m.factorial:ℝ)/‖aeval z (rising q (m+1))‖

theorem rise_eq (m : ℕ) (q : ℚ) (z : ℂ) (D a y θ : ℝ) (hD : 0<D)
    (hr : z.re+(q:ℝ)=D*(a+θ)) (hi : |z.im|=D*y) :
    riseRatio m q z=normalizedBlock m D a y θ := by
  unfold riseRatio normalizedBlock; rw [rising_eq_sampled m q z D a y θ hD hr hi]; ring

theorem pole_le (m : ℕ) (q : ℚ) (z : ℂ) (D a y θ : ℝ) (hD : 0<D)
    (hr : z.re+(q:ℝ)=D*(a+θ)) (hi : |z.im|=D*y) (hbound : 1≤z.re+(q:ℝ)+m) :
    poleRatio m q z ≤ (normalizedBlock m D a y θ)⁻¹ := by
  have H : 1≤‖z+((q:ℂ)+(m:ℂ))‖ := hbound.trans (by simpa [Complex.add_re,add_assoc] using Complex.re_le_norm (z+((q:ℂ)+m)))
  have he : rising q (m+1)=rising q m*(X+C (q+(m:ℚ))) := by unfold rising; rw [Finset.prod_range_succ]
  rw [←rise_eq m q z D a y θ hD hr hi]
  unfold poleRatio riseRatio
  rw [he,map_mul,norm_mul,map_add,aeval_X,aeval_C,map_add,map_natCast]
  have bound : ‖z+((q:ℂ)+(m:ℂ))‖⁻¹≤1 := inv_le_one_of_one_le₀ H
  calc
    _ = ((m.factorial:ℝ)/‖aeval z (rising q m)‖)*‖z+((q:ℂ)+m)‖⁻¹ := by simp [div_eq_mul_inv]; ring
    _ ≤ ((m.factorial:ℝ)/‖aeval z (rising q m)‖)*1 :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by simp

theorem rise_nonneg (m : ℕ) (q : ℚ) (z : ℂ) : 0≤riseRatio m q z := by unfold riseRatio; positivity
theorem pole_nonneg (m : ℕ) (q : ℚ) (z : ℂ) : 0≤poleRatio m q z := by unfold poleRatio; positivity

end OddZetaFour.G46.Analysis
