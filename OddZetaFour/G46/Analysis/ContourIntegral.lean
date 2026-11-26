import OddZetaFour.G46.Analysis.ContourMoment

/-! Relate the exact bent-contour integrals to the scaled frozen coordinates. -/
noncomputable section
namespace OddZetaFour.G46.Analysis
open Set Complex Polynomial OddZetaSix

def normalizedStart (e : BendEdge) : ℂ := pointAt e.1 (knotX e.2) (knotY e.2)

def normalizedStop (n : ℕ) (q : ℝ) (e : BendEdge) : ℂ :=
  if h : e.2.val < 17 then normalizedStart (e.1,⟨e.2.val+1,by omega⟩)
  else pointAt e.1 (knotX 17) (q/(46*(n : ℝ)))

def normalizedPoint (n : ℕ) (q : ℝ) (a : BendParam) : ℂ :=
  normalizedStart a.1+(a.2 : ℂ)*(normalizedStop n q a.1-normalizedStart a.1)

/-- Real coordinate on the upper projection of a normalized edge. -/
def normalizedX (a : BendParam) : ℝ :=
  if h : a.1.2.val < 17 then
    (1-a.2)*knotX a.1.2+a.2*knotX ⟨a.1.2.val+1,by omega⟩
  else knotX 17

/-- Nonnegative vertical coordinate on a finite edge or the truncated ray. -/
def normalizedY (n : ℕ) (q : ℝ) (a : BendParam) : ℝ :=
  if h : a.1.2.val < 17 then
    (1-a.2)*knotY a.1.2+a.2*knotY ⟨a.1.2.val+1,by omega⟩
  else (1-a.2)*knotY 17+a.2*(q/(46*(n : ℝ)))

private theorem pointAt_interp (s : Bool) (x y x' y' t : ℝ) :
    pointAt s x y + (t : ℂ)*(pointAt s x' y' - pointAt s x y) =
      pointAt s ((1-t)*x+t*x') ((1-t)*y+t*y') := by
  apply Complex.ext
  · simp only [pointAt_re,add_re,mul_re,ofReal_re,ofReal_im,sub_re,zero_mul,sub_zero]
    ring
  · simp only [pointAt_im,add_im,mul_im,ofReal_re,ofReal_im,sub_im,zero_mul,add_zero]
    ring

theorem normalizedPoint_eq_pointAt (n : ℕ) (q : ℝ) (a : BendParam) :
    normalizedPoint n q a = pointAt a.1.1 (normalizedX a) (normalizedY n q a) := by
  by_cases h : a.1.2.val < 17
  · simpa only [normalizedPoint,normalizedStart,normalizedStop,normalizedX,normalizedY,dite_eq_left h]
      using pointAt_interp a.1.1 (knotX a.1.2) (knotY a.1.2)
        (knotX ⟨a.1.2.val+1,by omega⟩) (knotY ⟨a.1.2.val+1,by omega⟩) a.2
  · have ha : a.1.2 = 17 := Fin.ext (by omega)
    simp only [normalizedPoint,normalizedStart,normalizedStop,normalizedX,normalizedY,dite_eq_right h]
    rw [ha,pointAt_interp]
    congr 1
    ring

theorem normalizedY_nonneg (n : ℕ) (q : ℝ) (hq : bendNodeY n 17 ≤ q) (a : BendParam)
    (ht : a.2 ∈ uIcc (0 : ℝ) 1) : 0 ≤ normalizedY n q a := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  unfold normalizedY
  split_ifs
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (knotY_nonneg _))
      (mul_nonneg ht.1 (knotY_nonneg _))
  · have hq' : 0 ≤ q := (bendNode_height_nonneg n 17).trans hq
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (knotY_nonneg _))
      (mul_nonneg ht.1 (div_nonneg hq' (by positivity)))

theorem normalizedPoint_re (n : ℕ) (q : ℝ) (a : BendParam) :
    (normalizedPoint n q a).re = normalizedX a := by
  rw [normalizedPoint_eq_pointAt,pointAt_re]

theorem normalizedPoint_abs_im (n : ℕ) (q : ℝ) (hq : bendNodeY n 17 ≤ q) (a : BendParam)
    (ht : a.2 ∈ uIcc (0 : ℝ) 1) : (|(normalizedPoint n q a).im| : ℝ) = normalizedY n q a := by
  rw [normalizedPoint_eq_pointAt,pointAt_im,abs_mul,abs_of_nonneg (normalizedY_nonneg n q hq a ht)]
  cases a.1.1 <;> simp [contourSide]
private theorem pointAt_shift (n : ℕ) (s : Bool) (x y : ℝ) :
    pointAt s (contourAbscissa n+46*(n : ℝ)*(x-knotX 0)) (46*(n : ℝ)*y) +
      (center n : ℂ) = ((46*(n : ℝ) : ℝ) : ℂ)*pointAt s x y+(bendShift n : ℂ) := by
  simp only [pointAt,bendShift]
  push_cast
  ring

private theorem edgeStart_shift (n : ℕ) (e : BendEdge) :
    edgeStart n e+(center n : ℂ) =
      ((46*(n : ℝ) : ℝ) : ℂ)*normalizedStart e+(bendShift n : ℂ) := by
  exact pointAt_shift n e.1 (knotX e.2) (knotY e.2)

private theorem edgeStop_shift (n : ℕ) (hn : 0 < n) (q : ℝ) (e : BendEdge) :
    edgeStop n q e+(center n : ℂ) =
      ((46*(n : ℝ) : ℝ) : ℂ)*normalizedStop n q e+(bendShift n : ℂ) := by
  unfold edgeStop normalizedStop
  split_ifs with h
  · exact edgeStart_shift n (e.1,⟨e.2.val+1,by omega⟩)
  · have hD : (46*(n : ℝ)) ≠ 0 := by positivity
    simpa only [mul_div_cancel₀ _ hD,bendNodeX] using
      pointAt_shift n e.1 (knotX 17) (q/(46*(n : ℝ)))

theorem edgeDelta_eq (n : ℕ) (hn : 0 < n) (q : ℝ) (e : BendEdge) :
    edgeDelta n q e = ((46*(n : ℝ) : ℝ) : ℂ)*(normalizedStop n q e-normalizedStart e) := by
  unfold edgeDelta
  linear_combination edgeStop_shift n hn q e - edgeStart_shift n e
theorem edgePoint_add_center_eq (n : ℕ) (hn : 0 < n) (q : ℝ) (a : BendParam) :
    edgePoint n q a+(center n : ℂ) =
      ((46*(n : ℝ) : ℝ) : ℂ)*normalizedPoint n q a+(bendShift n : ℂ) := by
  have ha := eq_sub_of_add_eq (edgeStart_shift n a.1)
  have hb := eq_sub_of_add_eq (edgeStop_shift n hn q a.1)
  unfold edgePoint edgeDelta normalizedPoint
  rw [ha,hb]
  ring

theorem edgePoint_re_add_one (n : ℕ) (hn : 0 < n) (q : ℝ) (a : BendParam) :
    (edgePoint n q a).re+1 = 46*(n : ℝ)*
      ((normalizedPoint n q a).re-41/46+bendShift n/(46*(n : ℝ))) := by
  have h := congrArg Complex.re (edgePoint_add_center_eq n hn q a)
  simp only [add_re, natCast_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at h
  unfold center at h
  push_cast at h
  calc
    _ = 46*(n : ℝ)*((normalizedPoint n q a).re-41/46)+bendShift n := by
      linarith only [h]
    _ = _ := by
      field_simp

theorem edgePoint_abs_im (n : ℕ) (hn : 0 < n) (q : ℝ) (a : BendParam) :
    |(edgePoint n q a).im| = 46*(n : ℝ)*|(normalizedPoint n q a).im| := by
  have h := congrArg Complex.im (edgePoint_add_center_eq n hn q a)
  simp only [add_im,natCast_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] at h
  rw [h,abs_mul,abs_of_nonneg (by positivity : (0 : ℝ) ≤ 46*(n : ℝ))]

theorem relative_shift_le (n : ℕ) (hn : 0 < n) :
    |bendShift n/(46*(n : ℝ))| ≤ 2/(46*(n : ℝ)) := by
  rw [abs_div,abs_of_nonneg (show 0 ≤ bendShift n by linarith [(bendShift_bounds n).1]),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 46*(n : ℝ))]
  exact div_le_div_of_nonneg_right (by linarith [(bendShift_bounds n).2]) (by positivity)

theorem normalizedPoint_re_ge (n : ℕ) (q : ℝ) (a : BendParam)
    (ht : a.2 ∈ uIcc (0 : ℝ) 1) :
    (11/20 : ℝ) ≤ (normalizedPoint n q a).re := by
  rw [normalizedPoint_re]
  refine knotX_first_ge.trans ?_
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  unfold normalizedX
  split_ifs with h
  · have ha := mul_le_mul_of_nonneg_left (knotX_ge_first a.1.2) (sub_nonneg.mpr ht.2)
    have hb := mul_le_mul_of_nonneg_left (knotX_ge_first ⟨a.1.2.val+1,by omega⟩) ht.1
    nlinarith only [ha,hb]
  · exact knotX_ge_first 17
private theorem pointAt_signed_im (s : Bool) (x y : ℝ) :
    contourSide s * (pointAt s x y).im = y := by
  cases s <;> simp [contourSide]

theorem edge_cone (n : ℕ) (q : ℝ) (hq : bendNodeY n 17 ≤ q) (a : BendParam)
    (ht : a.2 ∈ uIcc (0 : ℝ) 1) :
    |(edgePoint n q a).re-contourAbscissa n| ≤ 20*|(edgePoint n q a).im| := by
  let e := a.1
  let t := a.2
  let A := edgeStart n e
  let B := edgeStop n q e
  let x₀ := contourAbscissa n
  let s := contourSide e.1
  have hA : |A.re-x₀| ≤ 20*(s*A.im) := by
    simpa only [A,edgeStart,bendNode,pointAt_re,s,x₀,pointAt_signed_im]
      using bendNode_offset_le n e.2
  have hB : |B.re-x₀| ≤ 20*(s*B.im) := by
    unfold B edgeStop
    split_ifs with he
    · simpa only [bendNode,pointAt_re,s,x₀,pointAt_signed_im] using bendNode_offset_le n _
    · simp only [pointAt_re,s,x₀,pointAt_signed_im]
      exact (bendNode_offset_le n 17).trans (mul_le_mul_of_nonneg_left hq (by norm_num))
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hre : (edgePoint n q a).re-x₀ = (1-t)*(A.re-x₀)+t*(B.re-x₀) := by
    simp only [edgePoint,edgeDelta,A,B,e,t,add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,sub_re]
    ring
  have him : (edgePoint n q a).im = (1-t)*A.im+t*B.im := by
    simp only [edgePoint,edgeDelta,A,B,e,t,add_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,sub_im]
    ring
  have himle : s*(edgePoint n q a).im ≤ |(edgePoint n q a).im| := by
    unfold s
    cases e.1 <;> simp [contourSide, neg_le_abs, le_abs_self]
  calc
    _ ≤ |(1-t)*(A.re-x₀)|+|t*(B.re-x₀)| := by rw [hre]; exact abs_add_le ..
    _ = (1-t)*|A.re-x₀|+t*|B.re-x₀| := by rw [abs_mul,abs_mul,abs_of_nonneg ht0,abs_of_nonneg ht1]
    _ ≤ (1-t)*(20*(s*A.im))+t*(20*(s*B.im)) :=
      add_le_add (mul_le_mul_of_nonneg_left hA ht1) (mul_le_mul_of_nonneg_left hB ht0)
    _ = 20*(s*(edgePoint n q a).im) := by rw [him]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left himle (by norm_num)

theorem contourIntegrand_base_eq (n : ℕ) (z : ℂ) :
    contourIntegrand n 0 0 z = staircaseKernel n z * sixContourKernel z := by
  have h : kernelCenteredMultiplier n 0 0 = 1 := by simp [kernelCenteredMultiplier,evenBasis]
  simp [contourIntegrand,entryComplex,staircaseKernel,h]

end OddZetaFour.G46.Analysis

