import OddZetaFour.G46.Arithmetic.SmallCanonicalProfile
import OddZetaFour.G46.Arithmetic.SmallMidpointSweep
import OddZetaFour.G46.Arithmetic.SmallTileProfiles

/-! Use the frozen open-room checks and exact midpoint sweep to construct
the actual affine profiles consumed by the small-prime PNT bridge. -/

noncomputable section

open Set MeasureTheory

namespace OddZetaFour.G46.Arithmetic

open Certificate

private theorem smallAffineMeasure_continuous (F : ℤ → ℝ) (t : ℝ)
    (xs : List (SmallAffineWall × SmallAffineWall)) :
    Continuous (fun u => smallAffineMeasure F t u xs) := by
  induction xs with
  | nil => exact continuous_const
  | cons lh xs ih =>
    rcases lh with ⟨l,h⟩
    unfold smallAffineMeasure smallWallAt
    fun_prop

private theorem nonneg_at_closed_room (f : ℝ → ℝ) (h : Continuous f) {a b : ℝ}
    (hab : a < b) (hopen : ∀ u ∈ Ioo a b, 0 ≤ f u) :
    ∀ u ∈ Icc a b, 0 ≤ f u := by
  have hset : IsClosed {u : ℝ | 0 ≤ f u} := isClosed_le continuous_const h
  have hclosed := closure_minimal (show Ioo a b ⊆ {u : ℝ | 0 ≤ f u} from hopen) hset
  rw [closure_Ioo hab.ne] at hclosed
  exact hclosed

/-- The period integral and its exact mean on a checked room are obtained
from the same canonical affine wall expressions. -/
def smallActualRoomProfile (r : SmallRow) (hc : checkSmallRoomWalls r.a r.b = true)
    (hr : checkSmallRow r = true) : SmallAffineRoomProfile r := by
  let a := endpoint r.a
  let b := endpoint r.b
  let t := (a+b)/2
  let X := smallCanonicalSegments t
  let F (w : ℤ) : ℝ := w
  let G (w : ℤ) : ℝ := (((w.toNat-1)^2/4 : ℕ) : ℝ)
  let f (u : ℝ) := smallAffineMeasure F t u X
  let g (u : ℝ) := smallAffineMeasure G t u X
  have ab : a < b := (validInterval_sound (small_check_sound hr).1).2.2
  have ht : t ∈ Ioo a b := by dsimp only [t]; constructor <;> linarith
  have hf : Continuous f := smallAffineMeasure_continuous F t X
  have hg : Continuous g := smallAffineMeasure_continuous G t X
  have hactualF (u : ℝ) (hu : u ∈ Ioo a b) : smallPeriodicF u = f u :=
    small_period_integral_eq_canonical hc ht hu F
  have hactualG (u : ℝ) (hu : u ∈ Ioo a b) : smallPeriodicG u = g u :=
    small_period_integral_eq_canonical hc ht hu G
  have hFmid : smallMidF r = smallPeriodicF t := (smallRow_midpoint_moments hr).1
  have hGmid : smallMidG r = smallPeriodicG t := (smallRow_midpoint_moments hr).2
  refine ⟨f,g,hf,hg,?_,?_,hactualF,hactualG,?_,?_⟩
  · exact nonneg_at_closed_room f hf ab fun u hu => hactualF u hu ▸ smallPeriodicF_nonneg u
  · exact nonneg_at_closed_room g hg ab fun u hu => hactualG u hu ▸ smallPeriodicG_nonneg u
  · change (∫ u in a..b, smallAffineMeasure F t u X) = _
    rw [smallAffineMeasure_mean]
    change (b-a)*f t = (b-a)*smallMidF r
    rw [←hactualF t ht,hFmid]
  · change (∫ u in a..b, smallAffineMeasure G t u X) = _
    rw [smallAffineMeasure_mean]
    change (b-a)*g t = (b-a)*smallMidG r
    rw [←hactualG t ht,hGmid]

theorem smallAffineRoomProfiles_of_all_walls
    (h : smallBandRows.all (fun r => checkSmallRoomWalls r.a r.b) = true) :
    SmallAffineRoomProfiles := by
  intro r hr
  exact ⟨smallActualRoomProfile r (List.all_eq_true.mp h r hr)
    (List.all_eq_true.mp smallBandRows_checked r hr)⟩

end OddZetaFour.G46.Arithmetic
