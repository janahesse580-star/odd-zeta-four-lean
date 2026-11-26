import OddZetaFour.G46.Arithmetic.ShortWindowSummation
import OddZetaFour.G46.Arithmetic.LargePrimeTailRate

/-! Sum the certified 46 to 54 site rates with the factorial tail. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Certificate Filter Finset
open scoped Interval

private theorem samePoint_endpt {x y : Endpt} (h : samePoint x y = true) : x = y := by
  rcases x with ⟨xn,xd⟩
  rcases y with ⟨yn,yd⟩
  simp only [samePoint,decide_eq_true_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

private theorem chain_integral_div {α : Type*} (left right : α → Endpt)
    {rows : List α} {a b : Endpt} (h : checkBandChain left right b a rows = true)
    (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ P in endpoint a..endpoint b, f P) / 3220 =
      (rows.map (fun r => (∫ P in endpoint (left r)..endpoint (right r), f P)/3220)).sum := by
  induction rows generalizing a with
  | nil =>
    change samePoint a b = true at h
    simp [samePoint_endpt h]
  | cons r rows ih =>
    simp only [checkBandChain,Bool.and_eq_true] at h
    simp only [List.map_cons,List.sum_cons]
    rw [samePoint_endpt h.1,← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (endpoint (left r)) (endpoint (right r)))
      (hf.intervalIntegrable (endpoint (right r)) (endpoint b)),add_div,ih h.2.2]

private theorem sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map (fun x => f x+g x)).sum = (l.map f).sum+(l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    ring

theorem factorialTailWeight_integral_46_54 :
    (∫ x in (46 : ℝ)..54, factorialTailWeight x) = 3122/3 := by
  have h₁ (x : ℝ) (hx : x ∈ Set.uIcc (46 : ℝ) (140/3)) :
      factorialTailWeight x = -6*x+420 := by
    rw [Set.uIcc_of_le (by norm_num : (46 : ℝ) ≤ 140/3)] at hx
    have hx1 : 0 ≤ 140-x := by linarith [hx.2]
    have hx2 : 0 ≤ 140-2*x := by linarith [hx.2]
    have hx3 : 0 ≤ 140-3*x := by linarith [hx.2]
    norm_num [factorialTailWeight,Finset.sum_range_succ,max_eq_right hx1,
      max_eq_right hx2,max_eq_right hx3]
    ring
  have h₂ (x : ℝ) (hx : x ∈ Set.uIcc (140/3 : ℝ) 54) :
      factorialTailWeight x = -3*x+280 := by
    rw [Set.uIcc_of_le (by norm_num : (140/3 : ℝ) ≤ 54)] at hx
    have hx1 : 0 ≤ 140-x := by linarith [hx.2]
    have hx2 : 0 ≤ 140-2*x := by linarith [hx.2]
    have hx3 : 140-3*x ≤ 0 := by linarith [hx.1]
    norm_num [factorialTailWeight,Finset.sum_range_succ,max_eq_right hx1,
      max_eq_right hx2,max_eq_left hx3]
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (factorialTailWeight_continuous.intervalIntegrable 46 (140/3))
    (factorialTailWeight_continuous.intervalIntegrable (140/3) 54),
    intervalIntegral.integral_congr h₁,intervalIntegral.integral_congr h₂]
  rw [integral_affine_exact,integral_affine_exact]
  norm_num

private theorem highRow_endpoints {r : HighRow} (hr : r ∈ highRows) :
    0 < endpoint r.a ∧ endpoint r.a < endpoint r.b ∧ 1 < endpoint r.b := by
  have h := List.all_eq_true.mp highTail_checked.1 r hr
  unfold checkHighRow at h
  dsimp only at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hda,_,hab⟩ := validInterval_sound h.1.1.1.1.1
  have h₁ : 46*r.a.den ≤ r.a.num := h.1.1.1.1.2
  have hd : (0 : ℝ) < r.a.den := by exact_mod_cast hda
  have ha : 46 ≤ endpoint r.a := by
    unfold endpoint
    exact (le_div_iff₀ hd).mpr (by exact_mod_cast h₁)
  exact ⟨(by norm_num : (0 : ℝ) < 46).trans_le ha,hab,
    ((by norm_num : (1 : ℝ) < 46).trans_le ha).trans hab⟩

/-- Local input on the genuine standard majorant in the nine large-prime
rooms. The arbitrary constant absorbs bounded per-prime rounding. -/
def HighWindowPointwise (C : ℝ) : Prop :=
  ∀ r ∈ highRows, ∀ᶠ n : ℕ in atTop, ∀ p : ℕ,
    p.Prime → (p : ℝ)/(n : ℝ) ∈ Set.Ioo (endpoint r.a) (endpoint r.b) →
      signedPrimeExponent n p ≤
        (n : ℝ)*(highRowRate r ((p : ℝ)/n)+factorialTailWeight ((p : ℝ)/n))+C

private theorem highRow_pnt_rate {C : ℝ} (h : HighWindowPointwise C)
    {r : HighRow} (hr : r ∈ highRows) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, scaledCost n (endpoint r.a) (endpoint r.b) ≤
      (∫ P in endpoint r.a..endpoint r.b, highRowRate r P+factorialTailWeight P)/3220+δ := by
  obtain ⟨ha,hab,hb⟩ := highRow_endpoints hr
  have hf : Continuous (fun P => highRowRate r P+factorialTailWeight P) :=
    (highRowRate_continuous r).add factorialTailWeight_continuous
  apply scaledCost_rate_of_majorant (endpoint r.a) (endpoint r.b) ha hab.le
    (fun P => highRowRate r P+factorialTailWeight P) hf.continuousOn C _ hδ
  filter_upwards [h r hr, eventually_gt_atTop r.b.num] with n hn hn'
  intro p hp
  obtain ⟨hp,ha',hb'⟩ := (mem_scaledPrimes (endpoint_nonneg r.b)).mp hp
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_le r.b.num |>.trans_lt hn'
  have hb'' := lt_of_le_of_ne hb' (prime_ne_scaled_endpoint hp r.b hb hn')
  exact hn p hp ⟨(lt_div_iff₀ hnR).mpr ha',(div_lt_iff₀ hnR).mpr hb''⟩

theorem highSites_rate_of_pointwise {C : ℝ} (h : HighWindowPointwise C)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, scaledCost n 46 54 ≤ 733/3220+3122/(3*3220)+δ := by
  have hs := eventually_sum_rows_le highRows
    (fun r n => scaledCost n (endpoint r.a) (endpoint r.b))
    (fun r => (∫ P in endpoint r.a..endpoint r.b, highRowRate r P+factorialTailWeight P)/3220)
    (fun r hr => highRow_pnt_rate h hr) δ hδ
  have hf := chain_integral_div HighRow.a HighRow.b highRows_chain
    factorialTailWeight factorialTailWeight_continuous
  norm_num [endpoint,factorialTailWeight_integral_46_54] at hf
  have hb := highSite_integral_budget
  norm_num [highRows_upper,upperRat,Rat.cast_divInt] at hb
  have he : (highRows.map (fun r =>
      (∫ P in endpoint r.a..endpoint r.b, highRowRate r P+factorialTailWeight P)/3220)).sum =
      (highRows.map (fun r => (∫ P in endpoint r.a..endpoint r.b, highRowRate r P)/3220)).sum +
        3122/(3*3220) := by
    have hh (r : HighRow) :
        (∫ P in endpoint r.a..endpoint r.b, highRowRate r P+factorialTailWeight P)/3220 =
          (∫ P in endpoint r.a..endpoint r.b, highRowRate r P)/3220 +
          (∫ P in endpoint r.a..endpoint r.b, factorialTailWeight P)/3220 := by
      rw [intervalIntegral.integral_add ((highRowRate_continuous r).intervalIntegrable _ _)
        (factorialTailWeight_continuous.intervalIntegrable _ _),add_div]
    simp_rw [hh]
    rw [sum_map_add]
    norm_num [endpoint] at hf ⊢
    rw [← hf]
  filter_upwards [hs] with n hn
  have hc : scaledCost n 46 54 =
      (highRows.map (fun r => scaledCost n (endpoint r.a) (endpoint r.b))).sum := by
    simpa [endpoint] using scaledCost_eq_rowSum HighRow.a HighRow.b highRows_chain n
  rw [hc]
  rw [he] at hn
  linarith only [hn,hb]

theorem highBand_rate_of_pointwise {C : ℝ} (h : HighWindowPointwise C)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, scaledCost n 46 140 ≤ 733/3220+3746/2415+δ := by
  filter_upwards [highSites_rate_of_pointwise h (δ/2) (by positivity),
    largePrimeTail_rate (δ/2) (by positivity)] with n hs ht
  rw [scaledCost_split n 46 54 140 (by norm_num) (by norm_num) (by norm_num)]
  linarith only [hs,ht]

end OddZetaFour.G46.Arithmetic
