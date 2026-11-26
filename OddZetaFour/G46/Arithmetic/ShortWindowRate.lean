import OddZetaFour.G46.Certificate.Generated.ArithmeticTail
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Finite short-window row bounds and exact affine integration. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Certificate
open scoped Interval

/-- Real value of a rational endpoint in the frozen arithmetic table. -/
def endpoint (a : Endpt) : ℝ := (a.num : ℝ) / a.den

theorem validInterval_sound {a b : Endpt} (h : validInterval a b = true) :
    0 < a.den ∧ 0 < b.den ∧ endpoint a < endpoint b := by
  have h' : a.den ≠ 0 ∧ b.den ≠ 0 ∧ a.num*b.den < b.num*a.den := by
    simpa [validInterval, Bool.and_eq_true, and_assoc] using h
  obtain ⟨ha,hb,hle⟩ := h'
  have haR : 0 < (a.den : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hbR : 0 < (b.den : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
  exact ⟨Nat.pos_of_ne_zero ha,Nat.pos_of_ne_zero hb,
    (div_lt_div_iff₀ haR hbR).2 (by exact_mod_cast hle)⟩

theorem widthParts_sound {a b : Endpt} (ok : validInterval a b = true) :
    (widthParts a b).1 / ((widthParts a b).2 : ℝ) = endpoint b - endpoint a := by
  obtain ⟨hda,hdb,_⟩ := validInterval_sound ok
  have hsub : a.num*b.den ≤ b.num*a.den := by
    have h' : a.den ≠ 0 ∧ b.den ≠ 0 ∧ a.num*b.den < b.num*a.den := by
      simpa [validInterval, Bool.and_eq_true, and_assoc] using ok
    exact h'.2.2.le
  unfold widthParts endpoint
  push_cast [Nat.cast_sub hsub]
  have haR : (a.den : ℝ) ≠ 0 := by exact_mod_cast hda.ne'
  have hbR : (b.den : ℝ) ≠ 0 := by exact_mod_cast hdb.ne'
  field_simp

theorem midpointParts_pos {a b : Endpt} (ok : validInterval a b = true) :
    0 < (midpointParts a b).2 := by
  obtain ⟨hda,hdb,_⟩ := validInterval_sound ok
  unfold midpointParts
  change 0 < ((8*a.den*b.den : ℕ) : ℤ)
  exact_mod_cast (show 0 < 8*a.den*b.den by positivity)

theorem checkBandChain_find {α : Type*} (left right : α → Endpt) {xs : List α}
    {a b : Endpt} {P : ℝ}
    (ok : checkBandChain left right b a xs = true)
    (hlo : endpoint a < P) (hhi : P ≤ endpoint b) :
    ∃ r ∈ xs, endpoint (left r) < P ∧ P ≤ endpoint (right r) := by
  have same {u v : Endpt} (h : samePoint u v = true) : u = v := by
    rcases u with ⟨un,ud⟩
    rcases v with ⟨vn,vd⟩
    simp only [samePoint, decide_eq_true_eq] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  induction xs generalizing a with
  | nil =>
    have h := same ok
    exact False.elim ((not_lt_of_ge hhi) (h ▸ hlo))
  | cons r rs ih =>
    simp only [checkBandChain, Bool.and_eq_true] at ok
    by_cases hp : P ≤ endpoint (right r)
    · exact ⟨r,List.mem_cons_self,(same ok.1) ▸ hlo,hp⟩
    · obtain ⟨s,hs,hlo',hhi'⟩ := ih ok.2.2 (lt_of_not_ge hp)
      exact ⟨s,List.mem_cons_of_mem _ hs,hlo',hhi'⟩

/-- Frozen numerator of the short-window midpoint rate. -/
def shortMidNumerator (r : ShortRow) : ℤ :=
  let (p,D) := midpointParts r.a r.b
  let walls := 0 :: (p/2) :: endpoints.map (fun v => min ((v*D)%p) ((-v*D)%p))
  let isolated := 31*r.a.den ≤ r.a.num
  let kmax := (140*D/p).toNat
  let basis : Int := (List.range (kmax-r.q)).foldl (fun b j => b+140*D-
    (r.q+j+1 : Nat)*p) 0
  let penalty : Int := (segments walls).foldl (fun s (l,u) =>
    s+(u-l)*shortPenalty ((l+u)/2) p D r.q r.cutoff isolated) 0
  basis-70*D*r.cutoff+penalty

/-- This signed value is the rate before the common normalization. -/
def shortMidRate (r : ShortRow) : ℝ :=
  (shortMidNumerator r : ℝ) / ((midpointParts r.a r.b).2 : ℝ)

theorem short_check_sound {r : ShortRow} (ok : checkShortRow r = true) :
    validInterval r.a r.b = true ∧
    (endpoint r.b - endpoint r.a) * shortMidRate r / 3220 ≤ (shortUpper r : ℝ) := by
  have hok : (((validInterval r.a r.b && decide (25*r.a.den ≤ r.a.num)) &&
      decide (r.b.num ≤ 46*r.b.den)) &&
      (decide (31*r.a.den ≤ r.a.num) || decide (r.b.num ≤ 31*r.b.den))) = true ∧
      decide (r.q ≤ (140*(midpointParts r.a r.b).2/(midpointParts r.a r.b).1).toNat) = true ∧
      (r.upperDen != 0) = true ∧
      shortMidNumerator r * (widthParts r.a r.b).1 * r.upperDen ≤
        r.upperNum * (widthParts r.a r.b).2 * (midpointParts r.a r.b).2 * 3220 := by
    unfold checkShortRow at ok
    simpa only [shortMidNumerator, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using ok
  have hvalid : validInterval r.a r.b = true := by
    have h := hok.1
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1
  refine ⟨hvalid,?_⟩
  have hd : (0 : ℝ) < (midpointParts r.a r.b).2 := by
    exact_mod_cast midpointParts_pos hvalid
  have hden : (0 : ℝ) < r.upperDen := by
    exact_mod_cast (Nat.pos_of_ne_zero (by simpa using hok.2.2.1) : 0 < r.upperDen)
  have hwd : (0 : ℝ) < (widthParts r.a r.b).2 := by
    obtain ⟨ha,hb,_⟩ := validInterval_sound hvalid
    dsimp only [widthParts]
    exact_mod_cast Nat.mul_pos ha hb
  rw [← widthParts_sound hvalid]
  unfold shortMidRate shortUpper upperRat
  rw [Rat.cast_divInt]
  change ((widthParts r.a r.b).1 / ((widthParts r.a r.b).2 : ℝ)) *
    ((shortMidNumerator r : ℝ) / ((midpointParts r.a r.b).2 : ℝ)) / 3220 ≤
      (r.upperNum : ℝ) / (r.upperDen : ℝ)
  have h : (shortMidNumerator r : ℝ) * (widthParts r.a r.b).1 * r.upperDen ≤
      (r.upperNum : ℝ) * (widthParts r.a r.b).2 * (midpointParts r.a r.b).2 * 3220 := by
    exact_mod_cast hok.2.2.2
  apply (le_div_iff₀ hden).2
  have hv : (0 : ℝ) < (widthParts r.a r.b).2 * (midpointParts r.a r.b).2 * 3220 := by positivity
  apply (le_of_mul_le_mul_right _ hv)
  have he :
      ((widthParts r.a r.b).1 / ((widthParts r.a r.b).2 : ℝ)) *
        ((shortMidNumerator r : ℝ) / ((midpointParts r.a r.b).2 : ℝ)) / 3220 * (r.upperDen : ℝ) *
        ((widthParts r.a r.b).2 * ((midpointParts r.a r.b).2 : ℝ) * 3220) =
      (shortMidNumerator r : ℝ) * (widthParts r.a r.b).1 * r.upperDen := by
    calc
      _ = (((widthParts r.a r.b).1 : ℝ) / (widthParts r.a r.b).2 * (widthParts r.a r.b).2) *
            ((shortMidNumerator r : ℝ) / (midpointParts r.a r.b).2 * (midpointParts r.a r.b).2) *
            ((3220 : ℝ)⁻¹ * 3220) * r.upperDen := by ring
      _ = _ := by
        rw [div_mul_cancel₀ _ hwd.ne',div_mul_cancel₀ _ hd.ne',
          inv_mul_cancel₀ (by norm_num : (3220 : ℝ) ≠ 0),mul_one]
        ring
  rw [he]
  simpa only [mul_assoc] using h

theorem integral_affine_exact (a b u v : ℝ) :
    (∫ x in a..b, u*x+v) = (b-a)*(u*((a+b)/2)+v) := by
  have hi : IntervalIntegrable (fun x : ℝ => u*x) MeasureTheory.volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- An affine rate matching the checked short-window model at the midpoint
has integral below the stored rational upper bound, even for a signed rate. -/
theorem short_affine_integral_le {r : ShortRow} (ok : checkShortRow r = true)
    (u v : ℝ)
    (hmid : u*((endpoint r.a+endpoint r.b)/2)+v = shortMidRate r) :
    (∫ x in endpoint r.a..endpoint r.b, u*x+v) / 3220 ≤ (shortUpper r : ℝ) := by
  rw [integral_affine_exact, hmid]
  exact (short_check_sound ok).2

/-- The real sum of sound row budgets is bounded by the cast of the frozen
rational sum. This allows Stage 3A to combine rows without rechecking them. -/
theorem rowSum_le_upperSum {α : Type*} (rows : List α) (value : α → ℝ) (upper : α → ℚ)
    (h : ∀ r ∈ rows, value r ≤ (upper r : ℝ)) :
    (rows.map value).sum ≤ (upperSum upper rows : ℝ) := by
  induction rows with
  | nil => simp [upperSum]
  | cons r rows ih =>
    simp only [List.map_cons, List.sum_cons, upperSum, Rat.cast_add]
    exact add_le_add (h r (List.mem_cons_self ..))
      (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))

theorem shortBand_affine_budget (rows : List ShortRow) (u v : ShortRow → ℝ)
    (hcheck : ∀ r ∈ rows, checkShortRow r = true)
    (hmid : ∀ r ∈ rows, u r*((endpoint r.a+endpoint r.b)/2)+v r = shortMidRate r) :
    (rows.map (fun r => (∫ x in endpoint r.a..endpoint r.b, u r*x+v r) / 3220)).sum ≤
      (upperSum shortUpper rows : ℝ) :=
  rowSum_le_upperSum rows _ shortUpper
    (fun r hr => short_affine_integral_le (hcheck r hr) (u r) (v r) (hmid r hr))

theorem shortBands_cover {P : ℝ} (hl : 25 < P) (hu : P ≤ 46) :
    ∃ r ∈ shortRows, endpoint r.a < P ∧ P ≤ endpoint r.b := by
  have left_mem (r : ShortRow) (hr : r ∈ shortBelow31) : r ∈ shortRows :=
    List.mem_of_mem_take (by simpa only [shortBelow31] using hr)
  have right_mem (r : ShortRow) (hr : r ∈ shortAbove31) : r ∈ shortRows :=
    List.mem_of_mem_drop (by simpa only [shortAbove31] using hr)
  by_cases hp : P ≤ 31
  · obtain ⟨r,hr,h₁,h₂⟩ := checkBandChain_find ShortRow.a ShortRow.b shortBelow31_chain
      (by simpa [endpoint] using hl) (by simpa [endpoint] using hp)
    exact ⟨r,left_mem r hr,h₁,h₂⟩
  · obtain ⟨r,hr,h₁,h₂⟩ := checkBandChain_find ShortRow.a ShortRow.b shortAbove31_chain
      (by simpa [endpoint] using lt_of_not_ge hp) (by simpa [endpoint] using hu)
    exact ⟨r,right_mem r hr,h₁,h₂⟩

end OddZetaFour.G46.Arithmetic
