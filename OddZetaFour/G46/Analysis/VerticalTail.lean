import OddZetaFour.G46.Analysis.PhaseModel
import OddZetaSix.B40a.Analysis.PrimitiveVariation

/-! A negative derivative bound propagates the certified starting value
along the unbounded vertical part of the contour. -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic (Block phaseBlocks)
open OddZetaSix.B40a (circlePotential)
open OddZetaSix.B40a.Cert (sampleZ sample_sq)
open Set Filter Finset
open scoped Topology

open OddZetaSix.B40a.Cert (primReal prim_vertical_deriv)

def blockVerticalDeriv (x y : ℝ) (b : Block) : ℝ :=
  (b.weight : ℝ) * (Real.arctan ((x+b.right)/y) - Real.arctan ((x+b.left)/y))

def phaseVerticalDeriv (x y : ℝ) : ℝ :=
  -2*Real.pi + (phaseBlocks.map fun b => blockVerticalDeriv x y b).sum

private theorem blockSum_vertical_deriv (x y : ℝ) (hy : 0 < y) (bs : List Block) :
    HasDerivAt (fun u => (bs.map fun b =>
      (b.weight : ℝ) * (primReal (x+b.right) u - primReal (x+b.left) u)).sum)
      (bs.map fun b => blockVerticalDeriv x y b).sum y := by
  induction bs with
  | nil => simpa using (hasDerivAt_const y (0 : ℝ))
  | cons b bs ih =>
    have h := ((prim_vertical_deriv (x+b.right) y hy).sub
      (prim_vertical_deriv (x+b.left) y hy)).const_mul (b.weight : ℝ)
    simpa only [List.map_cons, List.sum_cons, blockVerticalDeriv, Pi.add_def, Pi.sub_def] using
      h.add ih

theorem phase_vertical_deriv (x y : ℝ) (hy : 0 < y) :
    HasDerivAt (phaseReal x) (phaseVerticalDeriv x y) y := by
  have h := ((hasDerivAt_id y).const_mul (-2 : ℝ)).mul_const Real.pi
  unfold phaseReal phaseVerticalDeriv
  simpa only [id_eq, mul_one, Pi.add_def, Pi.sub_def] using
    h.add (blockSum_vertical_deriv x y hy phaseBlocks)

private theorem arctan_sub_le_sub {a b : ℝ} (hab : a ≤ b) :
    Real.arctan b - Real.arctan a ≤ b-a := by
  rcases hab.lt_or_eq with hab | rfl
  · obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope Real.arctan
      (fun t => 1/(1+t^2)) hab
      (fun _ _ => Real.continuous_arctan.continuousWithinAt)
      (fun _ _ => Real.hasDerivAt_arctan _)
    have hb : 0 < b-a := sub_pos.mpr hab
    rw [eq_div_iff hb.ne'] at hc
    rw [←hc]
    apply mul_le_of_le_one_left hb.le
    exact (div_le_one (by positivity : 0 < 1+c^2)).mpr (by linarith only [sq_nonneg c])
  · simp

private def positiveBlockWidth (b : Block) : ℚ :=
  if 0 ≤ b.weight then b.weight*(b.right-b.left) else 0

private theorem positiveBlockWidth_sum :
    (phaseBlocks.map positiveBlockWidth).sum = (126/46:ℚ) := by decide +kernel

private theorem block_width_nonneg (b : Block) (hb : b∈phaseBlocks) :
    b.left ≤ b.right := by
  have h : phaseBlocks.all (fun a => decide (a.left≤a.right))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h b hb)

private theorem arctan_block_deriv (x y : ℝ) (hy : 0<y) (b : Block)
    (h : b.left≤b.right) :
    blockVerticalDeriv x y b ≤ (positiveBlockWidth b : ℝ)/y := by
  have hR : (b.left:ℝ)≤b.right := by exact_mod_cast h
  have hab : (x+(b.left:ℝ))/y ≤ (x+(b.right:ℝ))/y :=
    div_le_div_of_nonneg_right (by linarith) hy.le
  have hn := sub_nonneg.mpr (Real.arctan_mono hab)
  have hi := arctan_sub_le_sub hab
  unfold blockVerticalDeriv positiveBlockWidth
  split_ifs with hw
  · have hwR : 0 ≤ (b.weight:ℝ) := by exact_mod_cast hw
    have hr := mul_le_mul_of_nonneg_left hi hwR
    push_cast
    rw [←sub_div] at hr
    have hEq : x+(b.right:ℝ)-(x+(b.left:ℝ)) = (b.right:ℝ)-b.left := by ring
    rw [hEq,←mul_div_assoc] at hr
    exact hr
  · push_cast
    rw [zero_div]
    exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast le_of_not_ge hw) hn

private theorem phaseList_vertical_le (bs : List Block) (x y : ℝ) (hy : 0<y)
    (hs : ∀ b∈bs,b.left ≤ b.right) :
    (bs.map (blockVerticalDeriv x y)).sum ≤ ((bs.map positiveBlockWidth).sum : ℝ)/y := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons,Rat.cast_add,add_div]
    exact add_le_add (arctan_block_deriv x y hy b (hs b List.mem_cons_self))
      (ih fun c hc => hs c (List.mem_cons_of_mem _ hc))

theorem phaseVerticalDeriv_le (x y : ℝ) (hy : 0<y) :
    phaseVerticalDeriv x y ≤ -2*Real.pi+(126/46)/y := by
  have H := phaseList_vertical_le phaseBlocks x y hy (fun b hb=>block_width_nonneg b hb)
  rw [positiveBlockWidth_sum] at H
  norm_cast at H
  unfold phaseVerticalDeriv
  linarith

private def rayReal (x : ℝ) (c : ℂ) (y : ℝ) : ℝ := x^2-y^2-c.re
private def rayImag (x : ℝ) (c : ℂ) (y : ℝ) : ℝ := 2*x*y-c.im
private def rayDistSq (x : ℝ) (c : ℂ) (y : ℝ) : ℝ := (rayReal x c y)^2+(rayImag x c y)^2
private def rayDot (x : ℝ) (c : ℂ) (y : ℝ) : ℝ :=
  rayReal x c y*(-2*y)+rayImag x c y*(2*x)

private theorem rayDistSq_eq (x y : ℝ) (c : ℂ) :
    rayDistSq x c y = ‖(sampleZ x y)^2-c‖^2 := by
  rw [←Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [rayDistSq, rayReal, rayImag, sampleZ, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,mul_one,
    sub_zero]
  ring

private theorem rayDistSq_deriv (x y : ℝ) (c : ℂ) :
    HasDerivAt (rayDistSq x c) (2*rayDot x c y) y := by
  have hA : HasDerivAt (rayReal x c) (-2*y) y := by
    have H := ((hasDerivAt_const y (x^2)).sub ((hasDerivAt_id y).pow 2)).sub_const c.re
    unfold rayReal
    apply H.congr_deriv
    norm_num
    <;> ring
  have hB : HasDerivAt (rayImag x c) (2*x) y := by
    unfold rayImag
    simpa only [id_eq,mul_one] using ((hasDerivAt_id y).const_mul (2*x)).sub_const c.im
  unfold rayDistSq rayDot
  apply ((hA.pow 2).add (hB.pow 2)).congr_deriv
  norm_num
  <;> ring

private theorem rayDist_lower (x y U : ℝ) (c : ℂ) (hU : ‖c‖≤U) :
    ‖sampleZ x y‖^2-U ≤ ‖(sampleZ x y)^2-c‖ := by
  have h := norm_add_le ((sampleZ x y)^2-c) c
  rw [sub_add_cancel,norm_pow] at h
  linarith only [h,hU]

/-- The derivative of the single clipped logarithmic potential, once the
ray is outside the clipping disk. -/
theorem rayCirclePotential_deriv (x y r U : ℝ) (c : ℂ)
    (hr : 0<r) (hU : ‖c‖≤U) (hsep : r<‖sampleZ x y‖^2-U) :
    ∃ d : ℝ, HasDerivAt (fun t=>circlePotential c r ((sampleZ x t)^2)) d y ∧
      d ≤ 2*‖sampleZ x y‖/(‖sampleZ x y‖^2-U) := by
  let R := ‖sampleZ x y‖
  let W := ‖(sampleZ x y)^2-c‖
  have hlow : R^2-U ≤ W := rayDist_lower x y U c hU
  have hR : 0≤R := norm_nonneg _
  have hW : 0<W := (hr.trans hsep).trans_le hlow
  have hWr : r<W := hsep.trans_le hlow
  have hg : 0<rayDistSq x c y := by rw [rayDistSq_eq]; exact sq_pos_of_pos hW
  have h := ((rayDistSq_deriv x y c).log hg.ne').div_const 2
  have he : ∀ᶠ t in 𝓝 y, r<‖(sampleZ x t)^2-c‖ := by
    have C : Continuous (fun t : ℝ => ‖(sampleZ x t)^2-c‖) := by unfold sampleZ; fun_prop
    exact C.continuousAt.eventually (lt_mem_nhds hWr)
  have hd : HasDerivAt (fun t=>circlePotential c r ((sampleZ x t)^2))
      (rayDot x c y / rayDistSq x c y) y := by
    apply (h.congr_deriv (by ring)).congr_of_eventuallyEq
    apply he.mono
    intro t ht
    change circlePotential c r ((sampleZ x t)^2) = Real.log (rayDistSq x c t)/2
    rw [rayDistSq_eq,Real.log_pow]
    unfold circlePotential
    rw [max_eq_right ht.le]
    norm_num
  refine ⟨_,hd,?_⟩
  have hp : 0 < R^2-U := hr.trans hsep
  have hnum : rayDot x c y ≤ W*(2*R) := by
    have hE : (W*(2*R))^2-(rayDot x c y)^2 =
      (rayReal x c y*(2*x)-rayImag x c y*(-2*y))^2 := by
      have hQ : W^2=rayDistSq x c y := (rayDistSq_eq x y c).symm
      have hR2 : R^2=x*x+y*y := sample_sq x y
      simp only [mul_pow,hQ,hR2]
      unfold rayDot rayDistSq
      ring
    apply le_of_sq_le_sq (by linarith only [hE,sq_nonneg (rayReal x c y*(2*x)-rayImag x c y*(-2*y))])
    positivity
  calc
    _ = rayDot x c y/W^2 := by rw [rayDistSq_eq]
    _ ≤ (W*(2*R))/W^2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = (2*R)/W := by field_simp [hW.ne']
    _ ≤ (2*R)/(R^2-U) := div_le_div_of_nonneg_left (by positivity) hp hlow

theorem ray_ratio_antitone {U r s : ℝ} (hU : 0≤U) (hr : 0≤r) (hrs : r≤s)
    (hden : 0<r^2-U) : s/(s^2-U) ≤ r/(r^2-U) := by
  have hs : 0<s^2-U := hden.trans_le (sub_le_sub_right (pow_le_pow_left₀ hr hrs 2) _)
  apply (div_le_div_iff₀ hs hden).mpr
  have H := mul_nonneg (sub_nonneg.mpr hrs)
    (add_nonneg (mul_nonneg hr (hr.trans hrs)) hU)
  nlinarith only [H]

/-- The actual phase derivative plus the circle estimate has a uniform
negative upper bound once the contour reaches height seven. -/
theorem verticalSlope_le_neg_four (x y : ℝ) (hy : 7 ≤ y) :
    -2*Real.pi+(126/46)/y+(4*(70/46))*‖sampleZ x y‖/(‖sampleZ x y‖^2-3) ≤ -4 := by
  have hy0 : 0<y := by linarith
  have hR : 7 ≤ ‖sampleZ x y‖ := hy.trans (OddZetaSix.B40a.Cert.sample_lower_y x y)
  have h₁ := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤126/46)
    (by norm_num : (0:ℝ)<7) hy
  have H := ray_ratio_antitone (by norm_num : (0:ℝ)≤3)
    (by norm_num : (0:ℝ)≤7) hR (by norm_num : (0:ℝ)<7^2-3)
  have h₂ := mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ)≤4*(70/46))
  rw [mul_div_assoc]
  linarith only [h₁,h₂,Real.pi_gt_three]

private theorem tail_disk_outside (x y r : ℝ) (hy : 7≤y) (hr : r≤1) :
    r < ‖sampleZ x y‖^2-3 := by
  have hR := hy.trans (OddZetaSix.B40a.Cert.sample_lower_y x y)
  have E := pow_le_pow_left₀ (show (0:ℝ)≤7 by norm_num) hR 2
  linarith

/-- The entire ray has a linear drop, uniformly for all circles satisfying
the elementary frozen mass, radius, and center size conditions. -/
theorem vertical_field_le {ι : Type*} (s : Finset ι)
    (center : ι → ℂ) (radius mass : ι → ℝ)
    (hcenter : ∀ i∈s, ‖center i‖ ≤ 3)
    (hradius : ∀ i∈s, 0 < radius i ∧ radius i ≤ 1)
    (hmass : ∀ i∈s, 0 ≤ mass i) (hsum : ∑ i∈s, mass i = 1)
    (x y : ℝ) (hy : 7≤y) :
    let F := fun v => phaseReal x v + (140/46) *
      ∑ i∈s, mass i * circlePotential (center i) (radius i) ((sampleZ x v)^2)
    F y ≤ F 7 - 4*(y-7) := by
  let G := fun v => ∑ i∈s, mass i * circlePotential (center i) (radius i) ((sampleZ x v)^2)
  let F := fun v => phaseReal x v + (140/46:ℝ)*G v
  change F y ≤ F 7 - 4*(y-7)
  have derivatives (v : ℝ) (hv : 7≤v) : ∃ D, HasDerivAt F D v ∧ D≤-4 := by
    let R := ‖sampleZ x v‖
    let T := 2*R/(R^2-3)
    have h (i : ι) (hi : i∈s) :
        ∃ d, HasDerivAt (fun x' => mass i *
          circlePotential (center i) (radius i) ((sampleZ x x')^2)) d v ∧
          d≤mass i*T := by
      obtain ⟨d,hd,hD⟩ := rayCirclePotential_deriv x v (radius i) 3 (center i)
        (hradius i hi).1 (hcenter i hi) (tail_disk_outside x v (radius i) hv (hradius i hi).2)
      exact ⟨mass i*d,hd.const_mul _,mul_le_mul_of_nonneg_left hD (hmass i hi)⟩
    classical
    choose d hd hdLe using h
    let D := fun i => if hi : i∈s then d i hi else 0
    have hG : HasDerivAt G (∑ i∈s, D i) v := by
      unfold G
      apply HasDerivAt.fun_sum
      intro i hi
      simpa [D,hi] using hd i hi
    have hD : (∑ i∈s,D i)≤T := by
      rw [←one_mul T,←hsum,Finset.sum_mul]
      exact Finset.sum_le_sum (fun i hi=>by simpa [D,hi] using hdLe i hi)
    have hPhase := phase_vertical_deriv x v (by linarith)
    refine ⟨phaseVerticalDeriv x v + (140/46)*(∑ i∈s, D i), ?_, ?_⟩
    · unfold F
      simpa only [Pi.add_def] using hPhase.add (hG.const_mul (140/46:ℝ))
    · have H := add_le_add (phaseVerticalDeriv_le x v (by linarith))
        (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ)≤140/46))
      refine H.trans ?_
      unfold T R
      have hnum : (140/46:ℝ)*2 = 4*(70/46) := by norm_num
      rw [←mul_div_assoc (140/46:ℝ), ←mul_assoc (140/46:ℝ), hnum]
      exact verticalSlope_le_neg_four x v hv
  rcases hy.lt_or_eq with hY | rfl
  · choose Δ hΔ hLe using derivatives
    let step := fun v : ℝ=>if hv : 7≤v then Δ v hv else 0
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope F step hY
      (fun v hv=>by
        have := (hΔ v hv.1).continuousAt
        exact this.continuousWithinAt)
      (fun v hv=>by simpa [step,hv.1.le] using hΔ v hv.1.le)
    have H : (F y-F 7)/(y-7) ≤ -4 := by
      rw [←he]
      simpa [step,hc.1.le] using hLe c hc.1.le
    have HH := (div_le_iff₀ (sub_pos.mpr hY)).mp H
    linarith only [HH]
  · simp

end OddZetaFour.G46.Analysis

