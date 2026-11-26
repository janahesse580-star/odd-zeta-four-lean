import OddZetaFour.G46.Analysis.PanelCoverage
import OddZetaFour.G46.Analysis.BendGeometry
import OddZetaFour.G46.Certificate.Analytic.Stage1B.FullCertificate

/-! The integer panel partition uses exactly the raw frozen contour knots. -/

noncomputable section

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open Certificate.Analytic.Stage1B (fullCertificateChecked)

private theorem fixed_length : Stage1B.knots.length=18 := by decide +kernel

def fixedKnot (k : Fin 18) : IntPoint := Stage1B.knots[k.val]'(by rw [fixed_length]; exact k.isLt)

theorem fixedKnot_mem_index (k : Fin 18) :
    Stage1B.knots[k.val]? = some (fixedKnot k) :=
  List.getElem?_eq_getElem (by rw [fixed_length]; exact k.isLt)

private theorem fixedKnot_matches (k : Fin 18) : (fixedKnot k).matches (bendKnot k)=true := by
  have H := fullCertificateChecked.knotsEncoding
  rw [checkIntegerKnots,Bool.and_eq_true] at H
  have hj : k.val < (Generated.knots.zip Stage1B.knots).length := by
    rw [List.length_zip, knots_length, fixed_length,min_self]
    exact k.isLt
  have E : (Generated.knots.zip Stage1B.knots)[k.val]'hj = (bendKnot k,fixedKnot k) :=
    List.getElem_zip (h := hj)
  exact List.all_eq_true.mp H.2 (bendKnot k,fixedKnot k) (E ▸ List.getElem_mem hj)

theorem fixedKnot_complex (k : Fin 18) : pointComplex (fixedKnot k) =
    pointAt true (knotX k) (knotY k) := by
  have H := fixedKnot_matches k
  simp only [IntPoint.matches,Bool.and_eq_true,beq_iff_eq] at H
  have hs : (curveUnit:ℝ)≠0 := by norm_num [curveUnit]
  apply Complex.ext
  · simp only [pointComplex_re,pointAt_re,pointRealX,knotX]
    rw [Rat.cast_def]
    apply (div_eq_div_iff hs (by exact_mod_cast (bendKnot k).x.den_nz)).mpr
    exact_mod_cast (H.1.trans (mul_comm _ _))
  · simp only [pointComplex_im,pointAt_im,pointRealY,knotY,contourSide,ite_true,one_mul]
    rw [Rat.cast_def]
    apply (div_eq_div_iff hs (by exact_mod_cast (bendKnot k).y.den_nz)).mpr
    exact_mod_cast (H.2.trans (mul_comm _ _))

theorem last_knotY : knotY 17=7 := by
  unfold knotY
  exact_mod_cast (by decide +kernel : (bendKnot 17).y = 7)

end OddZetaFour.G46.Analysis
