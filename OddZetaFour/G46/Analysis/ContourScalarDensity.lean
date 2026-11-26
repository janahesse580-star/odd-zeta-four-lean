import OddZetaFour.G46.Analysis.WitnessDrift
import OddZetaFour.G46.Analysis.StaircaseTrigKernel
import OddZetaFour.G46.Analysis.ContourIntegral

/-! Pointwise integrable majorant for the weighted contour. -/
noncomputable section

namespace OddZetaFour.G46.Analysis

open OddZetaSix Complex Set

def FieldCap (peak : ℝ) : Prop :=
  ∀ (n : ℕ) (q : ℝ) (a : BendParam), 0 < n → bendNodeY n 17 ≤ q →
    a.2 ∈ Icc (0 : ℝ) 1 →
    phaseReal (normalizedX a) (normalizedY n q a) +
        (140/46)*potential ((normalizedPoint n q a)^2) ≤
      peak - 4*max (normalizedY n q a-7) 0

private theorem knot_x_cap (k : Fin 18) : knotX k ≤ 2 := by
  have h : ∀ k : Fin 18, (bendKnot k).x ≤ 2 := by decide +kernel
  change ((bendKnot k).x : ℝ) ≤ 2
  exact_mod_cast h k

private theorem edge_x_cap (a : BendParam)
    (ht : a.2 ∈ Icc (0 : ℝ) 1) : normalizedX a ≤ 2 := by
  unfold normalizedX
  split
  · apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (knot_x_cap _) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left (knot_x_cap _) ht.1))
    ring_nf <;> exact le_rfl
  · exact knot_x_cap _

theorem edge_density {peak : ℝ} (hcap : FieldCap peak)
    (n : ℕ) (hn : 0<n) (hlarge : driftCost+1 ≤ 4*staircaseScale n)
    (q : ℝ) (hq : bendNodeY n 17 ≤ q) (a : BendParam) (ht : a.2 ∈ Icc (0 : ℝ) 1)
    {η : ℝ} (hη : 0<η) :
    Real.exp (2*(fourRank n:ℝ)*potential (((edgePoint n q a+(center n:ℂ))/(46*(n:ℂ)))^2))*
      ‖bendWeight n q a‖ ≤
      (6*trigDecayConstant*staircaseScale n*
        Real.exp (staircaseScale n*(peak+blockFactorialConstant) +
          staircaseBlockError (staircaseScale n) η+8*driftCost+7))*(‖edgeDelta n q a.1‖*Real.exp (-normalizedY n q a)) := by
  let x := normalizedX a
  let y := normalizedY n q a
  let z := edgePoint n q a
  let ξ := normalizedPoint n q a
  let D := staircaseScale n
  let θ := bendShift n/D
  have hu : a.2 ∈ uIcc (0 : ℝ) 1 := by rwa [uIcc_of_le (by norm_num)]
  have hD : 0 < D := by dsimp [D,staircaseScale]; positivity
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hD₂ : 2 ≤ D := by dsimp [D,staircaseScale]; linarith only [hN]
  have hx : 11/20 ≤ x := by simpa only [normalizedPoint_re,x] using normalizedPoint_re_ge n q a hu
  have hX := edge_x_cap a ht
  have hY : 0 ≤ y := normalizedY_nonneg n q hq a hu
  have hθ : |θ| ≤ 2/D := relative_shift_le n hn
  have hθ₀ : 0 ≤ θ := div_nonneg (by linarith only [(bendShift_bounds n).1]) hD.le
  have hθD : θ*D ≤ 2 := (le_div_iff₀ hD).mp (abs_of_nonneg hθ₀ ▸ hθ)
  have hθ₁ : θ ≤ 1 :=
    (abs_of_nonneg hθ₀ ▸ hθ).trans ((div_le_one hD).mpr hD₂)
  have hcen : z.re + (center n : ℝ) = D*(x+θ) := by
    have H := congrArg Complex.re (edgePoint_add_center_eq n hn q a)
    simp only [Complex.add_re,Complex.natCast_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero,normalizedPoint_re] at H
    change z.re+(center n : ℝ)=D*x+bendShift n at H
    rw [H]
    dsimp only [θ]
    field_simp [hD.ne'] <;> ring
  have him : |z.im|=D*y := by
    rw [edgePoint_abs_im n hn q a,normalizedPoint_abs_im n q hq a hu]
    rfl
  have hncen : ‖z+(center n : ℂ)‖ ≤ 3*D*Real.exp y := by
    have H := Complex.norm_le_abs_re_add_abs_im (z+(center n : ℂ))
    simp only [Complex.add_re,Complex.natCast_re,Complex.add_im,Complex.natCast_im,add_zero,
      hcen, him] at H
    rw [abs_of_nonneg (mul_nonneg hD.le (by linarith only [hx,hθ₀]))] at H
    apply H.trans
    have E : x+θ+y ≤ 3*Real.exp y := by
      linarith only [Real.add_one_le_exp y,hθ₁,hX,hY]
    linear_combination D*E
  have hξ : ‖ξ‖ ≤ 2+y := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    dsimp only [ξ]
    rw [normalizedPoint_re,normalizedPoint_abs_im n q hq a hu,
      abs_of_nonneg (by linarith only [hx] : 0≤x)]
    linarith only [hX]
  have hsquare : ((edgePoint n q a+(center n:ℂ))/(46*(n:ℂ)))^2 = (ξ+(θ:ℂ))^2 := by
    rw [edgePoint_add_center_eq n hn]
    rw [show 46*(n:ℂ)=(D:ℂ) by simp [D,staircaseScale]]
    change (((D:ℂ)*ξ+(bendShift n:ℂ))/(D:ℂ))^2 = _
    rw [show ((D:ℂ)*ξ+(bendShift n:ℂ))/(D:ℂ) = ξ+(θ:ℂ) by
      rw [show (θ:ℂ) = (bendShift n:ℂ)/(D:ℂ) by exact Complex.ofReal_div ..]
      have hDc : (D:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hD.ne'
      field_simp [hDc] <;> ring]
  have hh : 2*(fourRank n:ℝ)=(140/46)*D := by unfold fourRank D staircaseScale; push_cast; ring
  have Q := potential_shift ξ (θ:ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hθ₀] at Q
  have hv : 2*‖ξ‖+θ ≤ 5+2*y := by linarith only [hξ,hθ₁]
  have hp := mul_le_mul hθD hv
    (add_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) (norm_nonneg ξ)) hθ₀)
    (by norm_num : (0:ℝ)≤2)
  have QE : (140/46)*D*potential ((ξ+(θ:ℂ))^2)+y ≤
      (140/46)*D*potential (ξ^2)+driftCost*(1+y) := by
    have U := mul_le_mul_of_nonneg_left Q (show 0≤(140/46)*D by positivity)
    have V := mul_le_mul_of_nonneg_left hp slope_nonneg
    unfold driftCost
    nlinarith only [U,V,slope_nonneg,hY,mul_nonneg slope_nonneg hY]
  have hf := mul_le_mul_of_nonneg_left (hcap n q a hn hq ht) hD.le
  have ha := absorb_height D y hlarge
  let k : ℤ := -(anchor n : ℤ)-1
  have hk : (k:ℝ)+1/2=contourAbscissa n := by
    unfold k contourAbscissa
    push_cast
    ring
  have htr := staircaseKernel_trig_bound hn hx hY hη
    (by simpa only [normalizedPoint_re,x,z,D,θ,staircaseScale] using
      edgePoint_re_add_one n hn q a)
    him hθ k (by rw [hk]; exact edge_cone n q hq a hu)
  let P := (140/46)*D*potential ((ξ+(θ:ℂ))^2)
  let K := D*(phaseReal x y+blockFactorialConstant)+staircaseBlockError D η
  let L := D*(peak+blockFactorialConstant)+staircaseBlockError D η+8*driftCost+7
  have S : ‖(contourSide a.1.1:ℂ)‖=1 := by cases a.1.1 <;> norm_num [contourSide]
  unfold bendWeight
  rw [hsquare,hh,contourIntegrand_base_eq,norm_mul,norm_mul,S,one_mul]
  let d := ‖edgeDelta n q a.1‖
  change Real.exp P*(d*‖staircaseKernel n z*sixContourKernel z‖) ≤ _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr (norm_nonneg _))
    (Real.exp_pos _).le).trans
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hncen (mul_nonneg (by norm_num : (0:ℝ)≤2)
      trigDecayConstant_positive.le)) (Real.exp_pos K).le
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
    (Real.exp_pos _).le).trans
  have X : P+y+K ≤ L+(-y) := by
    unfold P K L
    change D*(phaseReal x y+(140/46)*potential (ξ^2)) ≤
      D*(peak-4*max (y-7) 0) at hf
    linear_combination QE+hf+ha
  have M := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr X)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤6)
      trigDecayConstant_positive.le) hD.le) (norm_nonneg (edgeDelta n q a.1)))
  change Real.exp P*(d*(2*trigDecayConstant*(3*D*Real.exp y)*Real.exp K)) ≤
    (6*trigDecayConstant*D*Real.exp L)*(d*Real.exp (-y))
  calc
    _ = (6*trigDecayConstant*D*d)*Real.exp (P+y+K) := by
      rw [Real.exp_add (P+y) K,Real.exp_add P y]; ring
    _ ≤ (6*trigDecayConstant*D*d)*Real.exp (L+(-y)) := M
    _ = _ := by rw [Real.exp_add L (-y)]; ring

end OddZetaFour.G46.Analysis
