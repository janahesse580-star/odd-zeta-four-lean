import OddZetaFour.G46.Analysis.TransTableSound
import OddZetaFour.G46.Analysis.AtanSound

/-! Real interpretations of the reference angle bounds in the frozen table. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic

theorem fastTrans_encloses_pi {t : FastTrans} (h : t.check = true) :
    Encloses t.pi Real.pi := by
  have hc : t.lnTwo.lo ≤ Bounds.lnTwo.lo ∧ Bounds.lnTwo.hi ≤ t.lnTwo.hi ∧
      t.pi.lo ≤ Bounds.piBounds.lo ∧ Bounds.piBounds.hi ≤ t.pi.hi :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  have hl : (t.pi.lo:ℝ) ≤ (Bounds.piBounds.lo:ℝ) := by exact_mod_cast hc.2.2.1
  have hu : (Bounds.piBounds.hi:ℝ) ≤ (t.pi.hi:ℝ) := by exact_mod_cast hc.2.2.2
  exact ⟨hl.trans piBounds_encloses.1,piBounds_encloses.2.trans hu⟩

theorem fastTrans_atanAnchor_sound {t : FastTrans} (h : t.check = true) {k : ℕ} (hk : k < 64) :
    Encloses (t.atanTable.lookup k) (Real.arctan ((k:ℝ)/64)) := by
  have ht : t.atanTable.check (fun i => Bounds.atanPoint Bounds.piBounds ((i:ℤ)*unit/64))
      6 0 1 = true := (Bool.and_eq_true_iff.mp h).2
  have H := atanPoint_encloses piBounds_encloses ((k:ℤ)*unit/64)
  rw [unit_div64] at H
  push_cast at H
  have hr : Encloses (Bounds.atanPoint Bounds.piBounds (((0+1*k:ℕ):ℤ)*unit/64))
      (Real.arctan (((0+1*k:ℕ):ℝ)/64)) := by simpa using H
  simpa using smallTable_encloses (f := fun i => Real.arctan ((i:ℝ)/64)) ht
    (show k < 2^6 from hk) hr

end OddZetaFour.G46.Analysis
