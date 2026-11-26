import OddZetaFour.G46.Arithmetic.MiddleBandRate
import OddZetaFour.G46.Arithmetic.ShortWindowSummation
import OddZetaFour.G46.Arithmetic.BoundaryRate

/-! Signed PNT passage for open middle rooms, including the actual exceptional
prime cost at a shared endpoint. -/

noncomputable section

open Filter Finset
open scoped Topology Interval

namespace OddZetaFour.G46.Arithmetic

open Certificate

theorem scaledCost_rate_of_majorant_off_walls (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b))
    (hf₀ : ∀ x ∈ Set.Icc a b, 0 ≤ f x) (C : ℝ) (hC : 0 ≤ C)
    (walls : Finset ℚ) (hw : ∀ x ∈ walls, 1/2 < x)
    (h : ∀ᶠ n : ℕ in atTop, ∀ p ∈ scaledPrimes n a b,
      p ∉ frequencyWallPrimes walls n →
        signedPrimeExponent n p ≤ (n : ℝ)*f ((p : ℝ)/n)+C)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, scaledCost n a b ≤ (∫ x in a..b, f x)/3220+δ := by
  let w : ℕ → ℕ → ℝ := fun n p => (n : ℝ)*f ((p : ℝ)/n)+C
  have ht : Tendsto (fun n => OddZetaPNT.primeBandCost w n a b / 3220) atTop
      (nhds ((∫ x in a..b, f x)/3220)) := by
    apply Tendsto.div_const
    apply OddZetaPNT.primeBandCost_bounded_perturbation_limit w f a b |C| _
      ha hab (OddZetaPNT.primeWeightedInterval_continuous_limit f a b ha hab hf)
    filter_upwards with n p _
    dsimp [w]
    rw [add_sub_cancel_left]
  have hnear := ht.eventually (gt_mem_nhds (lt_add_of_pos_right
    ((∫ x in a..b, f x)/3220) (show 0 < δ/2 by positivity)))
  have hwall := (frequencyWallCost_tendsto_zero walls hw).eventually
    (gt_mem_nhds (show 0 < δ/2 by positivity))
  filter_upwards [h,hnear,hwall,eventually_gt_atTop (0 : ℕ)] with n hn hw' he hn₀
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
  let S := scaledPrimes n a b
  let E := frequencyWallPrimes walls n
  let err (p : ℕ) := if p ∈ E then primeExponent n p * Real.log (p : ℝ) else 0
  have hS (p : ℕ) (hp : p ∈ S) := (mem_scaledPrimes (ha.le.trans hab)).mp hp
  have hsum : (∑ p ∈ S, signedPrimeExponent n p * Real.log (p : ℝ)) ≤
      (∑ p ∈ S, w n p * Real.log (p : ℝ)) + ∑ p ∈ E, primeExponent n p * Real.log (p : ℝ) := by
    calc
      _ ≤ ∑ p ∈ S, (w n p * Real.log (p : ℝ) + err p) := by
        apply sum_le_sum
        intro p hp
        have hp' := hS p hp
        have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp'.1.one_le)
        by_cases hpe : p ∈ E
        · simp only [err, hpe, ite_true]
          have hnon := hf₀ _ ⟨(le_div_iff₀ hnR).mpr hp'.2.1.le, (div_le_iff₀ hnR).mpr hp'.2.2⟩
          have hw₀ : 0 ≤ w n p := add_nonneg (mul_nonneg hnR.le hnon) hC
          exact (mul_le_mul_of_nonneg_right (signedPrimeExponent_le_primeExponent n p) hlog).trans
            (le_add_of_nonneg_left (mul_nonneg hw₀ hlog))
        · simp only [err, hpe, ite_false, add_zero]
          exact mul_le_mul_of_nonneg_right (hn p hp hpe) hlog
      _ ≤ _ := by
        rw [sum_add_distrib]
        apply add_le_add le_rfl
        dsimp [err]
        rw [← sum_filter]
        apply sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
        intro p hp _
        have hprime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        exact mul_nonneg (primeExponent_nonneg n p)
          (Real.log_nonneg (by exact_mod_cast hprime.one_le))
  have hdiv : (∑ p ∈ S, w n p * Real.log (p : ℝ)) / normalizer n =
      OddZetaPNT.primeBandCost w n a b / 3220 := by
    unfold OddZetaPNT.primeBandCost normalizer S scaledPrimes
    rw [div_div, mul_comm ((n : ℝ)^2)]
  have hN := (div_le_div_of_nonneg_right hsum (normalizer_pos n hn₀).le)
  rw [add_div, hdiv] at hN
  change scaledCost n a b ≤ _ at hN
  change (∑ p ∈ E, primeExponent n p * Real.log (p : ℝ)) / normalizer n < δ/2 at he
  linarith only [hN, hw', he]

theorem chain_row_bounds {α : Type*} (left right : α → Endpt) {rows : List α}
    {a b : Endpt} (h : checkBandChain left right b a rows = true) {r : α} (hr : r ∈ rows) :
    endpoint a ≤ endpoint (left r) ∧ endpoint (right r) ≤ endpoint b := by
  induction rows generalizing a with
  | nil => simp at hr
  | cons t rows ih =>
    simp only [checkBandChain,Bool.and_eq_true] at h
    have hs := h.1
    have ht := h.2.2
    simp only [List.mem_cons] at hr
    have he : endpoint a = endpoint (left t) := by
      obtain ⟨h₁,h₂⟩ := (of_decide_eq_true hs : a.num = (left t).num ∧ a.den = (left t).den)
      unfold endpoint
      rw [h₁,h₂]
    have hlt := (validInterval_sound h.2.1).2.2
    rcases hr with rfl | hr
    · exact ⟨he.le,chain_endpoint_le left right ht⟩
    · obtain ⟨h₁,h₂⟩ := ih ht hr
      exact ⟨he.le.trans (hlt.le.trans h₁),h₂⟩

/-- One affine majorant per middle room, typically the support of the
capped layer sum at the frozen midpoint. -/
def MiddleWindowPointwise : Prop :=
  ∀ r ∈ middleBandRows, ∃ u v C : ℝ,
    0 ≤ C ∧
    u*((endpoint (middleLeft r)+endpoint (middleRight r))/2)+v ≤ middleMidRate r ∧
    (∀ x ∈ Set.Icc (endpoint (middleLeft r)) (endpoint (middleRight r)), 0 ≤ u*x+v) ∧
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, p.Prime →
      (p : ℝ)/(n : ℝ) ∈ Set.Ioo (endpoint (middleLeft r)) (endpoint (middleRight r)) →
      signedPrimeExponent n p ≤ (n : ℝ)*(u*((p : ℝ)/n)+v)+C

theorem middleRate_of_pointwise (h : MiddleWindowPointwise) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, scaledCost n (11/20) 25 ≤
      (upperSum middleUpper middleBandRows : ℝ)+δ := by
  have hs := eventually_sum_rows_le middleBandRows
    (fun r n => scaledCost n (endpoint (middleLeft r)) (endpoint (middleRight r)))
    (fun r => (middleUpper r : ℝ))
    (fun r hr ε hε => by
      obtain ⟨u,v,C,hC,hmid,hf₀,hp⟩ := h r hr
      have ok := checkedFastMiddle_row middleBandRows_checked hr
      have hab := (validInterval_sound (middle_check_sound ok).1).2.2
      have hbnds := chain_row_bounds middleLeft middleRight middleBandRows_chain hr
      have hlo : (11/20 : ℝ) ≤ endpoint (middleLeft r) := by
        simpa [endpoint] using hbnds.1
      have hhi : endpoint (middleRight r) ≤ (25 : ℝ) := by
        simpa [endpoint] using hbnds.2
      let wall : ℚ := ((middleRight r).num : ℚ)/(middleRight r).den
      have hwall : (1/2 : ℚ) < wall := by
        have hh : (1/2 : ℝ) < (wall : ℝ) := by
          have he : (wall : ℝ) = endpoint (middleRight r) := by simp [wall, endpoint]
          rw [he]
          linarith only [hlo,hab]
        apply (Rat.cast_lt (K := ℝ)).mp
        simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hh
      have hc : Continuous (fun P : ℝ => u*P+v) := by fun_prop
      have hpoint : ∀ᶠ n : ℕ in atTop,
          ∀ p ∈ scaledPrimes n (endpoint (middleLeft r)) (endpoint (middleRight r)),
            p ∉ frequencyWallPrimes {wall} n →
              signedPrimeExponent n p ≤ (n : ℝ)*(u*((p : ℝ)/n)+v)+C := by
        filter_upwards [hp,eventually_gt_atTop (0 : ℕ)] with n hn hn₀
        intro p hpW he
        have hnR : 0 < (n : ℝ) := by exact_mod_cast hn₀
        have hp' := (mem_scaledPrimes (endpoint_nonneg _)).mp hpW
        have hlo' := (lt_div_iff₀ hnR).mpr hp'.2.1
        have hhi' := (div_le_iff₀ hnR).mpr hp'.2.2
        have hneq : (p : ℝ)/n ≠ endpoint (middleRight r) := by
          intro hP
          apply he
          have hcut : (p : ℝ) ≤ 140*(n : ℝ) :=
            hp'.2.2.trans (mul_le_mul_of_nonneg_right (hhi.trans (by norm_num)) hnR.le)
          have hPq : (p : ℚ)/(n : ℚ) = wall := by
            apply (Rat.cast_injective (α := ℝ))
            simpa [wall,endpoint] using hP
          exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by exact_mod_cast hcut,hp'.1⟩,
            mem_singleton.mpr hPq⟩
        exact hn p hp'.1 ⟨hlo',lt_of_le_of_ne hhi' hneq⟩
      have hpnt := scaledCost_rate_of_majorant_off_walls
        (endpoint (middleLeft r)) (endpoint (middleRight r)) (by linarith only [hlo]) hab.le _
        hc.continuousOn hf₀ C hC {wall} (by intro x hx; rw [mem_singleton.mp hx]; exact hwall) hpoint ε hε
      have hi := middle_integral_le_of_support ok _ (hc.intervalIntegrable _ _) u v hmid
        (fun _ _ => le_rfl)
      filter_upwards [hpnt] with n hn
      exact hn.trans (add_le_add_left hi ε)) δ hδ
  filter_upwards [hs] with n hn
  have he := scaledCost_eq_rowSum middleLeft middleRight middleBandRows_chain n
  norm_num [endpoint] at he
  rw [he]
  have hu : (middleBandRows.map (fun r => (middleUpper r : ℝ))).sum ≤
      (upperSum middleUpper middleBandRows : ℝ) :=
    rowSum_le_upperSum _ _ middleUpper (fun _ _ => le_rfl)
  exact hn.trans (add_le_add_left hu δ)

end OddZetaFour.G46.Arithmetic

