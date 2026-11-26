import OddZetaFour.G46.Certificate.Arithmetic
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! The frozen integer sweep is an exact geometric integral of its
step profile. The theorem treats event insertion and each score moment
without evaluating any frozen table row. -/

noncomputable section

open Set MeasureTheory

namespace OddZetaFour.G46.Arithmetic

open private insertSmallEvent sweepSmall from OddZetaFour.G46.Certificate.Arithmetic

def smallEventShift (x : ℝ) : List (ℕ × ℤ) → ℤ
  | [] => 0
  | (w,d)::ws => (if (w : ℝ) < x then d else 0) + smallEventShift x ws

theorem smallEventShift_insert (x : ℝ) (w : ℕ) (d : ℤ) (ws : List (ℕ × ℤ)) :
    smallEventShift x (insertSmallEvent w d ws) =
      (if (w : ℝ) < x then d else 0) + smallEventShift x ws := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    rcases a with ⟨v,e⟩
    by_cases hl : w < v
    · simp only [insertSmallEvent, ite_eq_left hl,smallEventShift]
    by_cases he : w = v
    · have hb : (w == v) = true := by simpa using he
      rw [insertSmallEvent, ite_eq_right hl, ite_eq_left hb]
      subst w
      simp only [smallEventShift]
      by_cases ht : (v : ℝ) < x <;> simp [ht] <;> ring
    · have hb : ¬(w == v) = true := by simpa using he
      rw [insertSmallEvent, ite_eq_right hl, ite_eq_right hb]
      simp only [smallEventShift,ih]
      ring

inductive SmallOrderedEvents (D : ℕ) : ℕ → List (ℕ × ℤ) → Prop
  | last {l} : l < D → SmallOrderedEvents D l [(D,0)]
  | step {l w d ws} : l < w → SmallOrderedEvents D w ws →
      SmallOrderedEvents D l ((w,d)::ws)

theorem SmallOrderedEvents.prev_lt_end {D l : ℕ} {ws : List (ℕ × ℤ)}
    (h : SmallOrderedEvents D l ws) : l < D := by
  induction h with
  | last h => exact h
  | step h _ ih => exact h.trans ih

theorem SmallOrderedEvents.shift_eq_zero {D l : ℕ} {ws : List (ℕ × ℤ)}
    (h : SmallOrderedEvents D l ws) {x : ℝ} (hx : x ≤ (l : ℝ)) :
    smallEventShift x ws = 0 := by
  induction h with
  | last h => simp [smallEventShift]
  | @step l w d ws h _ ih =>
    have hh : (l : ℝ) < (w : ℝ) := by exact_mod_cast h
    simp only [smallEventShift, ite_eq_right (not_lt_of_ge (hx.trans hh.le)), zero_add]
    exact ih (hx.trans hh.le)

theorem SmallOrderedEvents.insert {D l w : ℕ} {d : ℤ} {ws : List (ℕ × ℤ)}
    (h : SmallOrderedEvents D l ws) (hl : l < w) (hw : w < D) :
    SmallOrderedEvents D l (insertSmallEvent w d ws) := by
  induction h with
  | last H =>
    rw [insertSmallEvent, ite_eq_left hw]
    exact .step hl (.last hw)
  | @step l v e ws H Hs ih =>
    rw [insertSmallEvent]
    split_ifs with hlt he
    · exact .step hl (.step hlt Hs)
    · exact .step H Hs
    · have hne : w ≠ v := by simpa using he
      exact .step H (ih (by omega))

def smallEventMoment (F : ℕ → ℕ) (l : ℕ) (h : ℤ) : List (ℕ × ℤ) → ℕ
  | [] => 0
  | (w,d)::ws => (w-l)*F h.toNat + smallEventMoment F w (h+d) ws

theorem sweepSmall_eq_eventMoments (l : ℕ) (h : ℤ) (f g : ℕ) (ws : List (ℕ × ℤ)) :
    (sweepSmall l h f g ws).1 = f+smallEventMoment id l h ws ∧
    (sweepSmall l h f g ws).2 = g+smallEventMoment (fun B => (B-1)^2/4) l h ws := by
  induction ws generalizing l h f g with
  | nil => simp [sweepSmall,smallEventMoment]
  | cons a ws ih =>
    rcases a with ⟨w,d⟩
    rw [sweepSmall]
    have hIH := ih w (h+d) (f+(w-l)*h.toNat) (g+(w-l)*((h.toNat-1)*(h.toNat-1)/4))
    simp only [smallEventMoment, id, pow_two, add_assoc] at *
    exact hIH

/-- Event weights are fixed across each open interval. The child interval
is integrated with the updated height. -/
theorem small_eventMoment_integral {D l : ℕ} {ws : List (ℕ × ℤ)}
    (hws : SmallOrderedEvents D l ws) (F : ℕ → ℕ) (h : ℤ) :
    let f := fun x : ℝ => (F (h+smallEventShift x ws).toNat : ℝ)
    IntervalIntegrable f volume l D ∧
      (∫ x in (l : ℝ)..(D : ℝ), f x) = (smallEventMoment F l h ws : ℝ) := by
  induction hws generalizing h with
  | @last l hl =>
    have hle : (l : ℝ) ≤ D := by exact_mod_cast hl.le
    have he : EqOn (fun x : ℝ => (F (h+smallEventShift x [(D,0)]).toNat : ℝ))
        (fun _ => (F h.toNat : ℝ)) (Ioo (l : ℝ) D) := by
      intro x hx
      simp [smallEventShift]
    refine ⟨(intervalIntegrable_congr_uIoo (uIoo_of_le hle ▸ he)).mpr intervalIntegrable_const,?_⟩
    change (∫ x in (l : ℝ)..D, (F (h+smallEventShift x [(D,0)]).toNat : ℝ)) = _
    rw [intervalIntegral.integral_congr_Ioo_of_le hle he,
      intervalIntegral.integral_const,smul_eq_mul]
    simp only [smallEventMoment, add_zero, Nat.cast_mul, Nat.cast_sub hl.le]
  | @step l w d ws hl hws ih =>
    let f (x : ℝ) := (F (h+smallEventShift x ((w,d)::ws)).toNat : ℝ)
    let g (x : ℝ) := (F ((h+d)+smallEventShift x ws).toNat : ℝ)
    have hle : (l : ℝ) ≤ w := by exact_mod_cast hl.le
    have hwe : (w : ℝ) ≤ D := by exact_mod_cast hws.prev_lt_end.le
    have he : EqOn f (fun _ => (F h.toNat : ℝ)) (Ioo (l : ℝ) w) := by
      intro x hx
      simp only [f,smallEventShift, ite_eq_right (not_lt_of_ge hx.2.le),
        hws.shift_eq_zero hx.2.le, add_zero]
    have hg : EqOn f g (Ioo (w : ℝ) D) := by
      intro x hx
      simp only [f,g,smallEventShift,ite_eq_left hx.1,add_assoc]
    obtain ⟨hlg,hig⟩ := ih (h+d)
    have hi₁ : IntervalIntegrable f volume l w :=
      (intervalIntegrable_congr_uIoo (uIoo_of_le hle ▸ he)).mpr intervalIntegrable_const
    have hi₂ : IntervalIntegrable f volume w D :=
      (intervalIntegrable_congr_uIoo (uIoo_of_le hwe ▸ hg)).mpr hlg
    refine ⟨hi₁.trans hi₂,?_⟩
    change (∫ x in (l : ℝ)..D, f x) = _
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
      intervalIntegral.integral_congr_Ioo_of_le hle he,
      intervalIntegral.integral_const,smul_eq_mul,
      intervalIntegral.integral_congr_Ioo_of_le hwe hg,hig]
    simp only [smallEventMoment, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hl.le]

end OddZetaFour.G46.Arithmetic
