import OddZetaFour.G46.Arithmetic.ShortWindowRate
import Batteries.Tactic.OpenPrivate

/-! The exact termwise integer inequalities checked by the small-band verifier. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate

/-- Soundness statement for the private termwise checker. The final pair
represents the integral remainder, starting at the preceding sample point. -/
def ValidHurwitzData (d top2 top3 tail2 tail3 : ℕ) :
    ℕ → ℕ → List (ℕ × ℕ) → Prop
  | 0, x, [(u,v)] => tail2 ≤ u*(x-d) ∧ tail3 ≤ v*(2*(x-d)*(x-d))
  | k+1, x, (u,v) :: ws =>
    top2 ≤ u*x*x ∧ top3 ≤ v*(x*x*x) ∧ ValidHurwitzData d top2 top3 tail2 tail3 k (x+d) ws
  | _, _, _ => False

-- Use the private recurrence from the frozen public Boolean checker.
open private hurwitzWitness in checkSmallRow

private theorem hurwitzWitness_sound (d top2 top3 tail2 tail3 k x s2 s3 : ℕ)
    (ws : List (ℕ × ℕ)) (u v : ℕ)
    (h : hurwitzWitness d top2 top3 tail2 tail3 k x s2 s3 ws = some (u,v)) :
    ValidHurwitzData d top2 top3 tail2 tail3 k x ws ∧
      u = s2+(ws.map Prod.fst).sum ∧ v = s3+(ws.map Prod.snd).sum := by
  induction k generalizing x s2 s3 ws with
  | zero =>
    rcases ws with _ | ⟨⟨u₀,v₀⟩, ws⟩
    · simp [hurwitzWitness] at h
    rcases ws with _ | ⟨w₁,ws⟩
    · simp only [hurwitzWitness, Bool.and_eq_true, decide_eq_true_eq] at h
      split at h <;> rename_i h'
      · have hv : (s2+u₀,s3+v₀) = (u,v) := Option.some.inj h
        exact ⟨h',by simpa using (congrArg Prod.fst hv).symm,
          by simpa using (congrArg Prod.snd hv).symm⟩
      · contradiction
    · simp [hurwitzWitness] at h
  | succ k ih =>
    rcases ws with _ | ⟨⟨u₀,v₀⟩, ws⟩
    · simp [hurwitzWitness] at h
    simp only [hurwitzWitness,Bool.and_eq_true,decide_eq_true_eq] at h
    split at h <;> rename_i h'
    · obtain ⟨hh,hu,hv⟩ := ih _ _ _ _ h
      refine ⟨⟨by simpa only [Nat.mul_assoc] using h'.1,h'.2,hh⟩,?_,?_⟩
      · simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using hu
      · simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using hv
    · contradiction

def smallHurwitzStart (r : SmallRow) : ℕ :=
  r.a.num+(if 11*r.a.num < 9*r.a.den then 2 else 1)*r.a.den

def smallMidScale (r : SmallRow) : ℕ := (midpointParts r.a r.b).2.toNat

def smallMidScores (r : SmallRow) : ℕ × ℕ :=
  smallScores (midpointParts r.a r.b).1.toNat (smallMidScale r)

def smallWitnessNumerator (r : SmallRow) (h2 h3 : ℕ) : ℕ :=
  140*(smallMidScores r).1*h2+((smallMidScores r).1+(smallMidScores r).2)*h3

/-- Success of the frozen checker gives the 20 termwise bounds, tail bound,
and exact final cross-multiplied budget with the original witness sums. -/
theorem small_check_sound {r : SmallRow} (ok : checkSmallRow r = true) :
    validInterval r.a r.b = true ∧ r.b.num ≤ r.b.den ∧
    ValidHurwitzData r.a.den (10^26*r.a.den*r.a.den) (10^26*r.a.den*r.a.den*r.a.den)
      (10^26*r.a.den) (10^26*r.a.den*r.a.den) 20 (smallHurwitzStart r) r.hurwitz ∧
    10^18*(widthParts r.a r.b).1*
        smallWitnessNumerator r (r.hurwitz.map Prod.fst).sum (r.hurwitz.map Prod.snd).sum ≤
      r.upperUnits*(widthParts r.a r.b).2*46*smallMidScale r*140*10^26 := by
  unfold checkSmallRow at ok
  simp only [midpointParts,widthParts] at ok
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  have h := ok.2
  split at h
  · contradiction
  · rename_i h2 h3 he
    have hw : hurwitzWitness r.a.den (10^26*r.a.den*r.a.den) (10^26*r.a.den*r.a.den*r.a.den)
        (10^26*r.a.den) (10^26*r.a.den*r.a.den) 20 (smallHurwitzStart r) 0 0 r.hurwitz =
        some (h2,h3) := by simpa only [smallHurwitzStart] using he
    obtain ⟨hv,hu1,hu2⟩ := hurwitzWitness_sound r.a.den _ _ _ _ 20 (smallHurwitzStart r)
      0 0 r.hurwitz h2 h3 hw
    refine ⟨ok.1.1,ok.1.2,hv,?_⟩
    have hh := of_decide_eq_true h
    simpa only [hu1,hu2,Nat.zero_add,smallWitnessNumerator,smallMidScores,smallMidScale,
      midpointParts,widthParts] using hh

end OddZetaFour.G46.Arithmetic
