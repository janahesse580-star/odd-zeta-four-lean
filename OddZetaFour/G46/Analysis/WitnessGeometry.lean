import OddZetaFour.G46.Certificate.Analytic.Generated.JensenIntData
import OddZetaSix.B40a.Analysis.SignedCircleEnergy

/-! The frozen circles decoded as a finite probability witness.
The Boolean component selects the reflection in the real axis. -/

noncomputable section
namespace OddZetaFour.G46.Analysis

open Certificate.Analytic Finset
open OddZetaSix.B40a (circlePotential continuous_circlePotential)
open OddZetaSix.B40a.Orbit (interaction)

abbrev CircleIndex := Fin Generated.intCircles.length × Bool

def rawCircle (i : Fin Generated.intCircles.length) : IntCircle :=
  Generated.intCircles.get i

def circleCenter (i : CircleIndex) : ℂ :=
  ⟨(rawCircle i.1).x/(circleScale : ℝ),
    (if i.2 then -(rawCircle i.1).y else (rawCircle i.1).y : ℤ)/(circleScale : ℝ)⟩

def circleRadius (i : CircleIndex) : ℝ := (rawCircle i.1).radius/(circleScale : ℝ)

def circleMass (i : CircleIndex) : ℝ := (rawCircle i.1).mass/(2*(massScale : ℝ))

private theorem witness_data :
    Generated.intCircles.all (fun c => decide (0 < c.radius ∧ 0 < c.mass)) = true ∧
    (Generated.intCircles.map IntCircle.mass).sum = massScale := by
  decide +kernel

theorem rawCircle_valid (i : Fin Generated.intCircles.length) :
    0 < (rawCircle i).radius ∧ 0 < (rawCircle i).mass :=
  of_decide_eq_true (List.all_eq_true.mp witness_data.1 _ (List.get_mem _ i))

theorem circleRadius_pos (i : CircleIndex) : 0 < circleRadius i := by
  exact div_pos (by exact_mod_cast (rawCircle_valid i.1).1) (by norm_num [circleScale])

theorem circleMass_pos (i : CircleIndex) : 0 < circleMass i := by
  exact div_pos (by exact_mod_cast (rawCircle_valid i.1).2) (by norm_num [massScale])

theorem circleMass_sum : ∑ i : CircleIndex, circleMass i = 1 := by
  have hi : (∑ i : Fin Generated.intCircles.length, (rawCircle i).mass) = massScale := by
    rw [← List.sum_ofFn]
    exact (congrArg List.sum (List.ofFn_getElem_eq_map _ IntCircle.mass)).trans witness_data.2
  have hs : (∑ i : Fin Generated.intCircles.length, ((rawCircle i).mass : ℝ)) = massScale :=
    by exact_mod_cast hi
  unfold circleMass
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [sum_add_distrib, ← sum_div, hs]
  norm_num [massScale]

def potential (w : ℂ) : ℝ :=
  ∑ i : CircleIndex, circleMass i * circlePotential (circleCenter i) (circleRadius i) w

def energy : ℝ :=
  ∑ i : CircleIndex, ∑ j : CircleIndex, circleMass i * circleMass j *
    interaction (circleCenter i) (circleCenter j) (circleRadius i) (circleRadius j)

def energyErrorSlope : ℝ := ∑ i : CircleIndex, circleMass i/circleRadius i

theorem potential_continuous : Continuous potential := by
  unfold potential
  exact continuous_finsetSum _ (fun i _ =>
    continuous_const.mul (continuous_circlePotential _ _ (circleRadius_pos i)))

theorem circleCenter_conj (i : Fin Generated.intCircles.length) :
    circleCenter (i,true) = (starRingEnd ℂ) (circleCenter (i,false)) := by
  apply Complex.ext <;> simp [circleCenter, neg_div]

end OddZetaFour.G46.Analysis
