import OddZetaFour.G46.Analysis.StaircaseField
import OddZetaFour.G46.Analysis.StaircaseBlockBounds
import OddZetaFour.G46.Analysis.StaircaseInventory

/-! A uniform finite-order logarithmic upper bound for the actual staircase kernel. -/
noncomputable section

namespace OddZetaFour.G46.Analysis

open OddZetaSix OddZetaSix.B40a.Cert Finset

private theorem zeroFraction_range (b : Fin 5) : 0 < zeroFraction b ∧ zeroFraction b ≤ 1 := by
  fin_cases b <;> norm_num [zeroFraction,zeroLength,zeroStart,zeroEnd,Int.toNat,
    Matrix.cons_val_zero,Matrix.cons_val_succ]

private theorem poleFraction_range (b : Fin 10) : 0 < poleFraction b ∧ poleFraction b ≤ 1 := by
  fin_cases b <;> norm_num [poleFraction,poleLength,offsets,Matrix.cons_val_zero,Matrix.cons_val_succ]

private theorem poleOffset_nonneg (b : Fin 10) : (-(1:ℝ)/2) ≤ poleStart b := by
  unfold poleStart
  have h : (0 : ℝ) ≤ offsets b := by positivity
  linarith

private theorem natScaled (n m : ℕ) : ((m*n : ℕ) : ℝ) = staircaseScale n*((m : ℝ)/46) := by
  unfold staircaseScale
  push_cast
  ring

/-- The estimate uses unshifted limiting coordinates, with total real drift at most
two sites. It holds uniformly at all heights, including the real-axis crossing. -/
theorem staircaseKernel_phase_bound {n : ℕ} (hn : 0 < n) {z : ℂ} {x y θ η : ℝ}
    (hx : 11/20 ≤ x) (hy : 0 ≤ y) (hη : 0 < η)
    (hreal : z.re+1=staircaseScale n*(x-41/46+θ))
    (him : |z.im|=staircaseScale n*y) (hθ : |θ|≤2/staircaseScale n) :
    ‖staircaseKernel n z‖ ≤ 2*‖z+(center n : ℂ)‖ *
      Real.exp (staircaseScale n*(phaseReal x y+blockFactorialConstant+2*y*Real.pi) +
        staircaseBlockError (staircaseScale n) η) := by
  let D := staircaseScale n
  have hN : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hD : 46≤D := by dsimp [D,staircaseScale]; linarith
  have hD₀ : 0<D := by linarith
  have hleft (b : Fin 5) : z.re+(((zeroStart b : ℚ)*n+1 : ℚ) : ℝ) =
      D*(x+leftStart b+θ) := by
    push_cast
    dsimp only [leftStart,D,staircaseScale] at *
    linear_combination hreal
  have hright (b : Fin 5) : z.re+((2*(center n : ℚ)-(zeroEnd b : ℚ)*n : ℚ) : ℝ) =
      D*(x+rightStart b+(θ+1/D)) := by
    push_cast
    rw [show D*(x+rightStart b+(θ+1/D))=D*(x+rightStart b+θ)+1 by
      rw [←add_assoc,mul_add]; field_simp [hD₀.ne']]
    dsimp only [rightStart,center,D,staircaseScale] at *
    push_cast
    linear_combination hreal
  have hpole (b : Fin 10) : z.re+(((18+offsets b)*n+1 : ℕ) : ℝ) =
      D*(x+poleStart b+θ) := by
    push_cast
    dsimp only [poleStart,D,staircaseScale] at *
    linear_combination hreal
  have hθL : |θ|≤3/D := hθ.trans (div_le_div_of_nonneg_right (by norm_num) hD₀.le)
  have hθR : |θ+1/D|≤3/D := by
    calc
      |θ+1/D| ≤ |θ|+|1/D| := abs_add_le _ _
      _ = |θ|+1/D := by rw [abs_of_nonneg (by positivity : 0≤1/D)]
      _ ≤ 2/D+1/D := add_le_add (show |θ|≤2/D from hθ) le_rfl
      _ = 3/D := by ring
  let Z (b : Fin 5) := blockField (x+leftStart b) y (zeroFraction b)+
    blockField (x+rightStart b) y (zeroFraction b)
  let P (b : Fin 10) := blockField (x+poleStart b) y (poleFraction b)
  let eZ := D*Real.pi*η+4/η
  let eP := 601+Real.log D
  have hZ (b : Fin 5) : zeroLeftRatio n b z*zeroRightRatio n b z ≤ Real.exp (D*Z b+2*eZ) := by
    obtain ⟨hw,hw₁⟩ := zeroFraction_range b
    have hm : ((zeroLength b*n : ℕ) : ℝ) = D*zeroFraction b := natScaled n (zeroLength b)
    have hl := staircase_rise_bound (zeroLength b*n) ((zeroStart b : ℚ)*n+1) z
      D (x+leftStart b) y θ (zeroFraction b) η hD₀ hy hw hw₁ hm hθL hη (hleft b) him
    have hr := staircase_rise_bound (zeroLength b*n) (2*(center n : ℚ)-(zeroEnd b : ℚ)*n) z
      D (x+rightStart b) y (θ+1/D) (zeroFraction b) η hD₀ hy hw hw₁ hm hθR hη (hright b) him
    unfold zeroLeftRatio zeroRightRatio
    apply (mul_le_mul hl hr (rise_nonneg _ _ _) (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_add]
    congr 1
    dsimp [Z,eZ]
    ring
  have hP (b : Fin 10) : denominatorRatio n b z ≤ Real.exp (-D*P b+eP) := by
    obtain ⟨hw,hw₁⟩ := poleFraction_range b
    have hm : ((poleLength b*n : ℕ) : ℝ) = D*poleFraction b := natScaled n (poleLength b)
    have ha : (1:ℝ)/20 ≤ x+poleStart b := by linarith only [hx,poleOffset_nonneg b]
    simpa only [denominatorRatio,poleLength,eP,P,Rat.cast_natCast,add_assoc] using
      staircase_pole_bound (poleLength b*n) (((18+offsets b)*n+1 : ℕ) : ℚ) z
        D (x+poleStart b) y θ (poleFraction b) hD hy hw hw₁ hm ha hθ
        (by simpa only [Rat.cast_natCast] using hpole b) him
  have hz := Finset.prod_le_prod₀ (s := Finset.univ) (fun b _ =>
    mul_nonneg (rise_nonneg _ _ _) (rise_nonneg _ _ _)) (fun b _ => hZ b)
  have hp := Finset.prod_le_prod₀ (s := Finset.univ) (fun b _ => pole_nonneg _ _ _) (fun b _ => hP b)
  rw [←Real.exp_sum] at hz hp
  have hsum : (∑ b, (D*Z b+2*eZ))+(∑ b,(-D*P b+eP)) =
      D*(phaseReal x y+blockFactorialConstant+2*y*Real.pi)+staircaseBlockError D η := by
    have hdecomp := staircase_phase_decompose x y
    change phaseReal x y+2*y*Real.pi+blockFactorialConstant=(∑ b, Z b)-∑ b,P b at hdecomp
    have he : phaseReal x y+blockFactorialConstant+2*y*Real.pi=(∑ b,Z b)-∑ b,P b := by
      linarith only [hdecomp]
    rw [he]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    dsimp [eZ,eP,staircaseBlockError]
    ring
  rw [staircaseKernel_norm_inventory,mul_assoc]
  have hnon : 0 ≤ ∏ b : Fin 10, denominatorRatio n b z :=
    Finset.prod_nonneg fun b _ => pole_nonneg _ _ _
  calc
    _ ≤ 2*‖z+(center n : ℂ)‖*
        (Real.exp (∑ b, (D*Z b+2*eZ))*Real.exp (∑ b, (-D*P b+eP))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hz hp hnon (Real.exp_pos _).le) (by positivity)
    _ = _ := by rw [←Real.exp_add,hsum]

end OddZetaFour.G46.Analysis

