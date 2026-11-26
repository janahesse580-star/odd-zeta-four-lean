import OddZetaFour.G46.Arithmetic.SmallSweepProfile
import OddZetaFour.G46.Arithmetic.SmallReciprocalBudget

/-! Exact transfer of the frozen integer midpoint evaluation to both
real period integrals. -/

noncomputable section

open Set MeasureTheory

namespace OddZetaFour.G46.Arithmetic

open Certificate

theorem smallEventMoment_eq_period (m D : ℕ) (hD : 0 < D) (F : ℕ → ℕ) :
    (smallEventMoment F 0 (smallSweepState m D).1 (smallSweepState m D).2 : ℝ)/D =
      ∫ u in (0 : ℝ)..1, (F (smallPeriodicScore ((m : ℝ)/D) u).toNat : ℝ) := by
  let G (u : ℝ) := (F (smallPeriodicScore ((m : ℝ)/D) u).toNat : ℝ)
  let H (x : ℝ) := (F ((smallSweepState m D).1 + smallEventShift x (smallSweepState m D).2).toNat : ℝ)
  have hdR : 0 < (D : ℝ) := by exact_mod_cast hD
  have heq : EqOn H (fun x => G (x/D)) (Ioo (0 : ℝ) D) := by
    intro x hx
    change H x = G (x/D)
    unfold H G
    rw [smallSweepState_eq_raw m D hD hx]
    unfold smallPeriodicScore
    obtain h | h := le_total 0 (smallPeriodicRaw ((m : ℝ)/D) (x/D))
    · rw [max_eq_right h]
    · rw [max_eq_left h, Int.toNat_of_nonpos h]
      rfl
  have h := (small_eventMoment_integral (smallSweepState_ordered m D hD) F
    (smallSweepState m D).1).2
  simp only [Nat.cast_zero] at h
  change (∫ x in (0 : ℝ)..(D : ℝ), H x) = _ at h
  rw [intervalIntegral.integral_congr_Ioo_of_le hdR.le heq,
    intervalIntegral.integral_comp_div G hdR.ne', smul_eq_mul, zero_div, div_self hdR.ne'] at h
  apply (div_eq_iff hdR.ne').mpr
  simpa only [G,mul_comm] using h.symm

/-- Neither moment needs a separate numerical validation. The compiled
certificate evaluator uses the very same sorted event integral. -/
theorem smallScores_eq_period_integrals (m D : ℕ) (hD : 0 < D) :
    (((smallScores m D).1 : ℝ)/D =
      ∫ u in (0 : ℝ)..1, (smallPeriodicScore ((m : ℝ)/D) u : ℝ)) ∧
    (((smallScores m D).2 : ℝ)/D =
      ∫ u in (0 : ℝ)..1, ((((smallPeriodicScore ((m : ℝ)/D) u).toNat-1)^2/4 : ℕ) : ℝ)) := by
  have h := sweepSmall_eq_eventMoments 0 (smallSweepState m D).1 0 0 (smallSweepState m D).2
  rw [smallScores_eq_sweepState]
  simp only [zero_add] at h
  rw [h.1,h.2]
  constructor
  · have hl := smallEventMoment_eq_period m D hD id
    have he (u : ℝ) : (id (smallPeriodicScore ((m : ℝ)/D) u).toNat : ℝ) =
        (smallPeriodicScore ((m : ℝ)/D) u : ℝ) := by
      simpa only [id, Int.cast_natCast] using
        congrArg (fun i : ℤ => (i : ℝ)) (Int.toNat_of_nonneg
          (smallPeriodicScore_bounds ((m : ℝ)/D) u).1)
    rw [hl]
    apply intervalIntegral.integral_congr
    intro u _
    exact he u
  · exact smallEventMoment_eq_period m D hD (fun B => (B-1)^2/4)

theorem smallMidpointParts_eq {a b : Endpt} (ok : validInterval a b = true) :
    (((midpointParts a b).1.toNat : ℝ)/((midpointParts a b).2.toNat : ℝ)) =
      (endpoint a+endpoint b)/2 := by
  obtain ⟨ha,hb,_⟩ := validInterval_sound ok
  have haR : (a.den : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbR : (b.den : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [midpointParts, Int.toNat_natCast,endpoint]
  push_cast
  field_simp [haR,hbR]
  <;> ring

/-- The two exact real means at the midpoint of a small certificate row. -/
theorem smallRow_midpoint_moments {r : SmallRow} (ok : checkSmallRow r = true) :
    let t := (endpoint r.a+endpoint r.b)/2
    (smallMidF r = (∫ u in (0 : ℝ)..1, (smallPeriodicScore t u : ℝ))) ∧
    (smallMidG r = (∫ u in (0 : ℝ)..1, ((((smallPeriodicScore t u).toNat-1)^2/4 : ℕ) : ℝ))) := by
  have hvalid := (small_check_sound ok).1
  have hD : 0 < smallMidScale r := by
    have h := midpointParts_pos hvalid
    unfold smallMidScale
    omega
  have h := smallScores_eq_period_integrals (midpointParts r.a r.b).1.toNat (smallMidScale r) hD
  have hm := smallMidpointParts_eq hvalid
  change (((midpointParts r.a r.b).1.toNat : ℝ)/(smallMidScale r : ℝ)) =
    (endpoint r.a+endpoint r.b)/2 at hm
  rw [hm] at h
  exact h

end OddZetaFour.G46.Arithmetic
