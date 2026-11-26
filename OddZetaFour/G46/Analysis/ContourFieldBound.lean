import OddZetaFour.G46.Analysis.PanelBridge
import OddZetaFour.G46.Analysis.ContourIntegral
import OddZetaFour.G46.Analysis.KnotEncoding

/-! Convert the compact panel bounds and linear tail decay to the contour
parameter used by the finite moment representation. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Set Certificate.Analytic
open Certificate.Analytic.Stage1B (fullCertificateChecked)

private theorem normalizedField_symm (F : ℂ → ℝ) (hF : ∀ z, F (star z)=F z)
    (n : ℕ) (q : ℝ) (a : BendParam) :
    F (normalizedPoint n q a) = F (pointAt true (normalizedX a) (normalizedY n q a)) := by
  rw [normalizedPoint_eq_pointAt]
  cases hs : a.1.1
  · have E (x y : ℝ) : pointAt false x y = star (pointAt true x y) := by
      apply Complex.ext <;> simp [contourSide,Complex.conj_re,Complex.conj_im]
    rw [E,hF]
  · rfl

theorem contour_field_bound_of_panel_and_tail (F : ℂ → ℝ) (hF : ∀ z, F (star z)=F z)
    (hEndpoint : ∀ e∈Stage1B.Full.endpointRows,
      F (pointComplex e.point) ≤ (e.upper:ℝ)/unit)
    (hCurvature : ∀ l r lower, l∈Stage1B.Full.endpointRows → r∈Stage1B.Full.endpointRows →
      checkSecond Stage1B.circles l.point r.point lower = true →
      ConvexOn ℝ (Icc 0 1) (fun t => F (segment (pointComplex l.point) (pointComplex r.point) t) +
        max 0 (-(lower:ℝ))/(unit:ℝ)*t^2/2))
    (hTail : ∀ y : ℝ, 7≤y → F (pointAt true (knotX 17) y) ≤
      F (pointAt true (knotX 17) 7) - 4*(y-7))
    (n : ℕ) (hn : 0<n) (q : ℝ) (hq : bendNodeY n 17 ≤ q)
    (a : BendParam) (ha : a.2 ∈ uIcc (0:ℝ) 1) :
    F (normalizedPoint n q a) ≤ (Stage1B.scalarCap:ℝ)/unit -
      4*max (normalizedY n q a-7) 0 := by
  have compact (k : Fin 18) (hk : k.val<17) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      F (pointAt true ((1-t)*knotX k+t*knotX ⟨k.val+1,by omega⟩)
        ((1-t)*knotY k+t*knotY ⟨k.val+1,by omega⟩)) ≤ (Stage1B.scalarCap:ℝ)/unit := by
    let next : Fin 18 := ⟨k.val+1,by omega⟩
    have H := checked_field_on_edges fullCertificateChecked.indexedGeometry F hEndpoint hCurvature
      (fixedKnot_mem_index k) (fixedKnot_mem_index next) ht
    rw [fixedKnot_complex,fixedKnot_complex] at H
    have E : segment (pointAt true (knotX k) (knotY k))
      (pointAt true (knotX next) (knotY next)) t =
        pointAt true ((1-t)*knotX k+t*knotX next) ((1-t)*knotY k+t*knotY next) := by
      apply Complex.ext <;> simp [segment,Complex.real_smul,Complex.mul_re,Complex.mul_im,contourSide]
    rwa [E] at H
  have hY7 (k : Fin 18) : knotY k≤7 := by
    unfold knotY
    exact_mod_cast (show ∀ k : Fin 18, (bendKnot k).y ≤ 7 by decide +kernel) k
  rw [normalizedField_symm F hF]
  rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at ha
  by_cases he : a.1.2.val<17
  · rw [normalizedX,normalizedY,dif_pos he,dif_pos he]
    have h := add_le_add (mul_le_mul_of_nonneg_left (hY7 a.1.2) (sub_nonneg.mpr ha.2))
      (mul_le_mul_of_nonneg_left (hY7 ⟨a.1.2.val+1,by omega⟩) ha.1)
    rw [max_eq_right (by linarith only [h]),mul_zero,sub_zero]
    exact compact a.1.2 he a.2 ha
  · rw [normalizedX,normalizedY,dif_neg he,dif_neg he]
    have hq7 : (7:ℝ) ≤ q/(46*(n:ℝ)) := by
      apply (le_div_iff₀ (by positivity : (0:ℝ)<46*(n:ℝ))).mpr
      simpa [bendNodeY,last_knotY,mul_comm] using hq
    let y := (1-a.2)*knotY 17+a.2*(q/(46*(n:ℝ)))
    have hy7 : (7:ℝ)≤y := by
      unfold y
      rw [last_knotY]
      linarith only [mul_le_mul_of_nonneg_left hq7 ha.1]
    change F (pointAt true (knotX 17) y) ≤ _ - 4*max (y-7) 0
    rw [max_eq_left (sub_nonneg.mpr hy7)]
    apply (hTail y hy7).trans
    apply sub_le_sub_right
    have H := compact 16 (by decide) 1 (by norm_num)
    simpa [last_knotY] using H

end OddZetaFour.G46.Analysis

