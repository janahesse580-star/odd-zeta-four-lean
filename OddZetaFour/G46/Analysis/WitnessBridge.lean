import OddZetaFour.G46.Analysis.WitnessDistance
import OddZetaFour.G46.Analysis.JensenSum
import OddZetaFour.G46.Certificate.Analytic.Stage1B.FullCertificate

/-! Interpret the sum of the checked Jensen rows as a lower bound for
the energy of the actual frozen circle witness. -/

noncomputable section
namespace OddZetaFour.G46.Analysis

open Certificate.Analytic Finset
open OddZetaSix.B40a.Orbit (interaction)

private def energyPair (i j : Fin Generated.intCircles.length) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, circleMass (i,a)*circleMass (j,b)*
    interaction (circleCenter (i,a)) (circleCenter (j,b)) (circleRadius (i,a)) (circleRadius (j,b))

theorem jensenPair_le_energyPair (i j : Fin Generated.intCircles.length) :
    (jensenPair (rawCircle i) (rawCircle j):ℝ) / ((jensenDenominator:ℝ)*unit) ≤
      energyPair i j := by
  have hm (a b : Bool) : 0 ≤ circleMass (i,a)*circleMass (j,b) :=
    mul_nonneg (circleMass_pos _).le (circleMass_pos _).le
  let lower (a b : Bool) : ℝ := circleMass (i,a)*circleMass (j,b)*
    ((fastLogLo (100*clippedDistanceSq (rawCircle i) (rawCircle j) (a != b)):ℝ)/(2*unit))
  have hsum : (∑ a, ∑ b, lower a b) ≤ energyPair i j := by
    unfold energyPair
    exact sum_le_sum (fun a _ => sum_le_sum (fun b _ =>
      mul_le_mul_of_nonneg_left (clippedDistanceSq_log_bound i j a b) (hm a b)))
  have hnorm : (∑ a, ∑ b, lower a b) =
      (jensenPair (rawCircle i) (rawCircle j):ℝ) / ((jensenDenominator:ℝ)*unit) := by
    simp only [Fintype.sum_bool,lower,circleMass,jensenPair,jensenDenominator,
      Bool.true_bne,Bool.false_bne,Bool.not_true,Bool.not_false,
      Int.cast_mul,Int.cast_add,Int.cast_ofNat]
    field_simp [show (massScale:ℝ) ≠ 0 by norm_num [massScale],unit_pos.ne']
    ring
  rwa [hnorm] at hsum

private theorem list_sum_indexed {α β : Type*} [AddCommMonoid β] (xs : List α) (f : α → β) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  rw [←List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map xs f).symm

theorem jensenNumerator_le_energy :
    (jensenNumerator Generated.intCircles Generated.intCircles:ℝ) /
      ((jensenDenominator:ℝ)*unit) ≤ energy := by
  have he : energy = ∑ i : Fin Generated.intCircles.length, ∑ j : Fin Generated.intCircles.length,
      energyPair i j := by
    unfold energy energyPair
    simp only [Fintype.sum_prod_type]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have hs : (jensenNumerator Generated.intCircles Generated.intCircles:ℝ) =
      ∑ i : Fin Generated.intCircles.length, ∑ j : Fin Generated.intCircles.length,
        (jensenPair (rawCircle i) (rawCircle j):ℝ) := by
    have hs' : jensenNumerator Generated.intCircles Generated.intCircles =
        ∑ i : Fin Generated.intCircles.length, ∑ j : Fin Generated.intCircles.length,
          jensenPair (rawCircle i) (rawCircle j) := by
      unfold jensenNumerator
      rw [list_sum_indexed]
      apply sum_congr rfl
      intro i _
      rw [list_sum_indexed]
      rfl
    exact_mod_cast hs'
  rw [hs,he,Finset.sum_div]
  apply sum_le_sum
  intro i _
  rw [Finset.sum_div]
  exact sum_le_sum (fun j _ => jensenPair_le_energyPair i j)

theorem frozen_jensen_energy_lower :
    (Stage1B.jensenLower:ℝ)/unit ≤ energy := by
  have h := checkFastJensenRows_sum Stage1B.fullCertificateChecked.energyCount
    Stage1B.fullCertificateChecked.energyRows
  rw [Stage1B.fullCertificateChecked.energySum] at h
  have h' : (Stage1B.jensenLower:ℝ)*(jensenDenominator:ℝ) ≤
      (jensenNumerator Generated.intCircles Generated.intCircles:ℝ) := by exact_mod_cast h
  have hd : 0 < (jensenDenominator:ℝ) := by exact_mod_cast jensenDenominator_pos
  apply le_trans ?_ jensenNumerator_le_energy
  apply (div_le_div_iff₀ unit_pos (mul_pos hd unit_pos)).2
  nlinarith only [mul_le_mul_of_nonneg_right h' unit_pos.le]

end OddZetaFour.G46.Analysis
