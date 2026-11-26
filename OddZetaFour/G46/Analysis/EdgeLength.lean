import OddZetaFour.G46.Analysis.ContourIntegral

/-! Uniform weighted length of the fixed polygon and both infinite rays. -/
noncomputable section
namespace OddZetaFour.G46.Analysis
open Complex Filter MeasureTheory Set Finset
open scoped Interval

private theorem knot_box_rat : ∀ k : Fin 18,
    0 ≤ (bendKnot k).x ∧ (bendKnot k).x ≤ 2 ∧
    0 ≤ (bendKnot k).y ∧ (bendKnot k).y ≤ 7 := by decide +kernel

private theorem knot_box (k : Fin 18) :
    0 ≤ knotX k ∧ knotX k ≤ 2 ∧ 0 ≤ knotY k ∧ knotY k ≤ 7 := by
  unfold knotX knotY
  obtain ⟨hx,hx',hy,hy'⟩ := knot_box_rat k
  exact ⟨by exact_mod_cast hx,by exact_mod_cast hx',by exact_mod_cast hy,by exact_mod_cast hy'⟩

private theorem norm_pointAt_sub (s : Bool) (x y x' y' : ℝ) :
    ‖pointAt s x' y'-pointAt s x y‖ ≤ |x'-x|+|y'-y| := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_eq
  simp only [sub_re,sub_im,pointAt_re,pointAt_im,←mul_sub,abs_mul]
  cases s <;> simp [contourSide]

/-- Unit exponential reserve makes the length estimate independent of truncation. -/
def lengthWeight (n : ℕ) (q : ℝ) (a : BendParam) : ℝ :=
  ‖edgeDelta n q a.1‖*Real.exp (-normalizedY n q a)

private theorem integrate_profile (a b : ℝ) :
    ∫ t : ℝ in (0:ℝ)..1, (b-a)*Real.exp (-((1-t)*a+t*b)) =
      Real.exp (-a)-Real.exp (-b) := by
  have E : (fun t : ℝ => (1-t)*a+t*b)=(fun t=>a+(b-a)*t) := by funext t; ring
  have der (t : ℝ) : HasDerivAt (fun u : ℝ => -Real.exp (-((1-u)*a+u*b)))
      ((b-a)*Real.exp (-((1-t)*a+t*b))) t := by
    have L : HasDerivAt (fun t : ℝ => (1-t)*a+t*b) (b-a) t := by
      rw [E]
      simpa only [mul_one,id_eq] using (((hasDerivAt_id t).const_mul (b-a)).const_add a)
    exact ((L.neg.exp).neg).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have I : IntervalIntegrable (fun t : ℝ => (b-a)*Real.exp (-((1-t)*a+t*b))) volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>der t) I]
  simp <;> ring

/-- Each of the 36 directed edges has weighted length at most `414n`. -/
theorem length_row (n : ℕ) (hn : 0 < n) (q : ℝ) (hq : bendNodeY n 17 ≤ q) (e : BendEdge) :
    ∫ t : ℝ in Ioc 0 1, lengthWeight n q (e,t) ≤ 414*(n : ℝ) := by
  have hD : (0:ℝ)<46*(n:ℝ) := by positivity
  have hc : Continuous (fun t : ℝ => lengthWeight n q (e,t)) := by
    by_cases he : e.2.val < 17
    · simp only [lengthWeight,normalizedY,dite_eq_left he]
      let A := knotY e.2
      let B := knotY ⟨e.2.val+1,by omega⟩
      change Continuous (fun t : ℝ => ‖edgeDelta n q e‖*Real.exp (-((1-t)*A+t*B)))
      fun_prop
    · simp only [lengthWeight,normalizedY,dite_eq_right he]
      fun_prop
  rw [←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)]
  have hd := edgeDelta_eq n hn q e
  by_cases he : e.2.val < 17
  · let j : Fin 18 := ⟨e.2.val+1,by omega⟩
    have hx := knot_box e.2
    have hy := knot_box j
    have hmax : |knotX j-knotX e.2|+|knotY j-knotY e.2| ≤ 9 := by
      have hX : |knotX j-knotX e.2| ≤ 2 := abs_le.mpr ⟨by linarith [hx.2.1,hy.1],by linarith [hx.1,hy.2.1]⟩
      have hY : |knotY j-knotY e.2| ≤ 7 := abs_le.mpr ⟨by linarith [hx.2.2.2,hy.2.2.1],by linarith [hx.2.2.1,hy.2.2.2]⟩
      linarith
    have hδ : ‖edgeDelta n q e‖ ≤ 414*(n:ℝ) := by
      rw [hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD,normalizedStart,normalizedStop,dite_eq_left he]
      simp only [normalizedStart]
      have h := (norm_pointAt_sub e.1 (knotX e.2) (knotY e.2) (knotX j) (knotY j)).trans hmax
      linarith [mul_le_mul_of_nonneg_left h hD.le]
    calc
      _ ≤ ∫ t : ℝ in (0:ℝ)..1, 414*(n:ℝ) := by
        apply intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
        intro t ht
        have ht' : t ∈ uIcc (0:ℝ) 1 := by simpa [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using ht
        have hy' := normalizedY_nonneg n q hq (e,t) ht'
        exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy'))).trans hδ
      _ = _ := by simp
  · have hlast : e.2=17 := Fin.ext (by omega)
    let a := knotY 17
    let b := q/(46*(n:ℝ))
    have hab : a ≤ b := by
      apply (le_div_iff₀ hD).mpr
      unfold bendNodeY at hq
      simpa [a,mul_comm] using hq
    have hδ : ‖edgeDelta n q e‖ ≤ (46*(n:ℝ))*(b-a) := by
      rw [hd,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hD,normalizedStart,normalizedStop,dite_eq_right he,hlast]
      apply mul_le_mul_of_nonneg_left _ hD.le
      simpa only [sub_self,abs_zero,zero_add,abs_of_nonneg (sub_nonneg.mpr hab)] using norm_pointAt_sub e.1 (knotX 17) a (knotX 17) b
    have hI : Continuous (fun t : ℝ => (46*(n:ℝ))*((b-a)*Real.exp (-((1-t)*a+t*b)))) := by fun_prop
    calc
      _ ≤ ∫ t : ℝ in (0:ℝ)..1, (46*(n:ℝ))*((b-a)*Real.exp (-((1-t)*a+t*b))) := by
        apply intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable 0 1) (hI.intervalIntegrable 0 1)
        intro t _
        simp only [lengthWeight,normalizedY,dite_eq_right he,←mul_assoc]
        exact mul_le_mul_of_nonneg_right hδ (Real.exp_pos _).le
      _ = (46*(n:ℝ))*(Real.exp (-a)-Real.exp (-b)) := by rw [intervalIntegral.integral_const_mul,integrate_profile]
      _ ≤ _ := by
        have ha : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (knotY_nonneg 17))
        have h := mul_le_mul_of_nonneg_left (show Real.exp (-a)-Real.exp (-b) ≤ 1 by linarith [Real.exp_pos (-b)]) hD.le
        linarith

end OddZetaFour.G46.Analysis
