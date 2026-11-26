import OddZetaFour.G46.Arithmetic.WeightedPNT
import OddZetaFour.G46.Arithmetic.ShortWindowSummation

/-! Signed prime cost can be bounded by any finite cover of nonnegative
continuous tile majorants and a negligible wall contribution. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Filter Finset Set
open scoped Interval Topology

structure PrimeRateTile where
  lo : ℝ
  hi : ℝ
  rate : ℝ → ℝ
  hLo : 0 < lo
  hOrd : lo ≤ hi
  continuous : ContinuousOn rate (Icc lo hi)
  nonneg : ∀ x ∈ Icc lo hi, 0 ≤ rate x

def PrimeRateTile.budget (t : PrimeRateTile) : ℝ := (∫ x in t.lo..t.hi,t.rate x)/3220

def PrimeRateTile.weight (t : PrimeRateTile) (C : ℝ) (n p : ℕ) : ℝ :=
  (n : ℝ)*t.rate ((p : ℝ)/n)+C

def PrimeRateTile.primeCost (t : PrimeRateTile) (C : ℝ) (n : ℕ) : ℝ :=
  OddZetaPNT.primeBandCost (t.weight C) n t.lo t.hi/3220

theorem PrimeRateTile.primeCost_tendsto (t : PrimeRateTile) (C : ℝ) :
    Tendsto (t.primeCost C) atTop (𝓝 t.budget) := by
  apply Tendsto.div_const
  apply OddZetaPNT.primeBandCost_bounded_perturbation_limit (t.weight C) t.rate t.lo t.hi |C| _
    t.hLo t.hOrd (OddZetaPNT.primeWeightedInterval_continuous_limit t.rate t.lo t.hi
      t.hLo t.hOrd t.continuous)
  filter_upwards with n p _
  simp [PrimeRateTile.weight]

theorem PrimeRateTile.weight_nonneg (t : PrimeRateTile) (C : ℝ) (hC : 0 ≤ C)
    (n p : ℕ) (hn : 0 < n) (hp : p ∈ scaledPrimes n t.lo t.hi) :
    0 ≤ t.weight C n p := by
  obtain ⟨_,hlo,hhi⟩ := (mem_scaledPrimes (t.hLo.le.trans t.hOrd)).mp hp
  have hnR : (0 : ℝ) < n := by positivity
  exact add_nonneg (mul_nonneg hnR.le (t.nonneg _ ⟨(le_div_iff₀ hnR).mpr hlo.le,
    (div_le_iff₀ hnR).mpr hhi⟩)) hC

private theorem list_sum_ge_member {α : Type*} (f : α → ℝ) (ts : List α)
    (hf : ∀ x ∈ ts, 0 ≤ f x) {t : α} (ht : t ∈ ts) :
    f t ≤ (ts.map f).sum := by
  induction ts with
  | nil => simp at ht
  | cons a ts ih =>
    simp only [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp ht with rfl|ht
    · have h : 0 ≤ (ts.map f).sum := by
        apply List.sum_nonneg
        intro z hz
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        exact hf x (List.mem_cons_of_mem _ hx)
      linarith
    · exact (ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)) ht).trans
        (le_add_of_nonneg_left (hf a List.mem_cons_self))

private theorem sum_listSwap {α β : Type*} (S : Finset α) (ts : List β) (f : α → β → ℝ) :
    (∑ p ∈ S,(ts.map (f p)).sum) = (ts.map (fun t => ∑ p ∈ S,f p t)).sum := by
  induction ts with
  | nil => simp
  | cons a ts ih => simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]

private theorem PrimeRateTile.primeCost_eq_sum (t : PrimeRateTile) (C : ℝ) (n : ℕ) :
    t.primeCost C n = (∑ p ∈ scaledPrimes n t.lo t.hi,
      t.weight C n p * Real.log p) / normalizer n := by
  unfold PrimeRateTile.primeCost OddZetaPNT.primeBandCost scaledPrimes normalizer
  rw [div_div,mul_comm ((n : ℝ)^2)]

theorem list_map_sum_le_of_le {α : Type*} (l : List α) (f g : α → ℝ)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h _ List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

private theorem map_sum_div_eq {α : Type*} (ts : List α) (W : α → ℝ) (D : ℝ) :
    (ts.map W).sum/D = (ts.map (fun t => W t/D)).sum := by
  induction ts with
  | nil => simp
  | cons a as ih => simp only [List.map_cons,List.sum_cons,add_div,ih]

theorem finite_tile_rate (a b : ℝ) (hb : 0 ≤ b) (tiles : List PrimeRateTile)
    (C : ℝ) (hC : 0 ≤ C) (E : ℕ → Finset ℕ)
    (hE : ∀ n, E n ⊆ scaledPrimes n a b)
    (hWall : Tendsto (fun n : ℕ =>
      (∑ p ∈ E n, primeExponent n p*Real.log p)/normalizer n) atTop (𝓝 0))
    (hpoint : ∀ᶠ n : ℕ in atTop, ∀ p ∈ scaledPrimes n a b, p ∉ E n →
      ∃ t ∈ tiles, p ∈ scaledPrimes n t.lo t.hi ∧
        signedPrimeExponent n p ≤ t.weight C n p)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, scaledCost n a b ≤ (tiles.map PrimeRateTile.budget).sum+δ := by
  classical
  have hs := eventually_sum_rows_le tiles (fun t => t.primeCost C) PrimeRateTile.budget
    (fun t _ ε hε => ((t.primeCost_tendsto C).eventually
      (gt_mem_nhds (lt_add_of_pos_right t.budget hε))).mono fun _ h => h.le)
    (δ/2) (by positivity)
  have hw := hWall.eventually (gt_mem_nhds (show 0 < δ/2 by positivity))
  filter_upwards [hs,hw,hpoint,eventually_gt_atTop (0 : ℕ)] with n hrate hwall hp hn
  let S := scaledPrimes n a b
  let F (p : ℕ) (t : PrimeRateTile) := if p ∈ scaledPrimes n t.lo t.hi then
    t.weight C n p*Real.log p else 0
  let W (t : PrimeRateTile) := ∑ p ∈ scaledPrimes n t.lo t.hi,t.weight C n p*Real.log p
  let err (p : ℕ) := if p ∈ E n then primeExponent n p*Real.log p else 0
  have hF (p : ℕ) (t : PrimeRateTile) : 0 ≤ F p t := by
    unfold F
    split_ifs with hm
    · have hprime := ((mem_scaledPrimes (t.hLo.le.trans t.hOrd)).mp hm).1
      exact mul_nonneg (t.weight_nonneg C hC n p hn hm)
        (Real.log_nonneg (by exact_mod_cast hprime.one_le))
    · rfl
  have hsum : (∑ p ∈ S,signedPrimeExponent n p*Real.log p) ≤
      (tiles.map W).sum + ∑ p ∈ E n,primeExponent n p*Real.log p := by
    calc
      _ ≤ ∑ p ∈ S,((tiles.map (F p)).sum+err p) := by
        apply sum_le_sum
        intro p hS
        have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by
          exact_mod_cast ((mem_scaledPrimes hb).mp hS).1.one_le)
        by_cases hEp : p ∈ E n
        · have hN : 0 ≤ (tiles.map (F p)).sum :=
            List.sum_nonneg (by
              intro z hz
              obtain ⟨t,_,rfl⟩ := List.mem_map.mp hz
              exact hF p t)
          have herror : err p = primeExponent n p*Real.log p := by simp [err,hEp]
          rw [herror]
          exact (mul_le_mul_of_nonneg_right (signedPrimeExponent_le_primeExponent n p)
            hlog).trans (le_add_of_nonneg_left hN)
        · obtain ⟨t,ht,htp,hcost⟩ := hp p hS hEp
          have h := list_sum_ge_member (F p) tiles (fun u _ => hF p u) ht
          have herror : err p = 0 := by simp [err,hEp]
          rw [herror,add_zero]
          have h' : signedPrimeExponent n p*Real.log p ≤ F p t := by
            unfold F
            rw [ite_eq_left htp]
            exact mul_le_mul_of_nonneg_right hcost hlog
          exact h'.trans h
      _ = (tiles.map (fun t => ∑ p ∈ S,F p t)).sum +
          ∑ p ∈ E n,primeExponent n p*Real.log p := by
        rw [sum_add_distrib,sum_listSwap]
        have he : S.filter (fun p => p ∈ E n) = E n := by
          ext p
          exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hE n h,h⟩⟩
        simp only [err,←sum_filter,he]
      _ ≤ _ := by
        refine add_le_add ?_ le_rfl
        apply list_map_sum_le_of_le
        intro t _
        have hfilter : S.filter (fun p => p ∈ scaledPrimes n t.lo t.hi) ⊆
            scaledPrimes n t.lo t.hi := fun _ h => (mem_filter.mp h).2
        simp only [F,←sum_filter,W]
        apply sum_le_sum_of_subset_of_nonneg hfilter
        intro p ht _
        have hp' := ((mem_scaledPrimes (t.hLo.le.trans t.hOrd)).mp ht).1
        exact mul_nonneg (t.weight_nonneg C hC n p hn ht)
          (Real.log_nonneg (by exact_mod_cast hp'.one_le))
  have hdiv := div_le_div_of_nonneg_right hsum (normalizer_pos n hn).le
  rw [add_div,map_sum_div_eq] at hdiv
  simp only [W, ←PrimeRateTile.primeCost_eq_sum] at hdiv
  change scaledCost n a b ≤ (tiles.map (fun t => t.primeCost C n)).sum +
    (∑ p ∈ E n, primeExponent n p*Real.log p)/normalizer n at hdiv
  linarith only [hdiv,hrate,hwall]

end OddZetaFour.G46.Arithmetic
