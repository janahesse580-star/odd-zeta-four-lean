import OddZetaFour.G46.Arithmetic.ShortWindowModel
import OddZetaFour.G46.Arithmetic.WeightedPNT

/-! Signed PNT summation over the two frozen short-window bands. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Certificate Filter Finset
open scoped Interval

private theorem samePoint_sound {x y : Endpt} (h : samePoint x y = true) : x = y := by
  rcases x with ⟨xn,xd⟩
  rcases y with ⟨yn,yd⟩
  simp only [samePoint,decide_eq_true_eq] at h
  obtain ⟨rfl,rfl⟩ := h
  rfl

theorem endpoint_nonneg (x : Endpt) : 0 ≤ endpoint x := by
  unfold endpoint
  positivity

theorem chain_endpoint_le {α : Type*} (left right : α → Endpt) {rows : List α}
    {a b : Endpt} (h : checkBandChain left right b a rows = true) :
    endpoint a ≤ endpoint b := by
  induction rows generalizing a with
  | nil =>
    change samePoint a b = true at h
    rw [samePoint_sound h]
  | cons r rows ih =>
    simp only [checkBandChain,Bool.and_eq_true] at h
    rw [samePoint_sound h.1]
    exact (validInterval_sound h.2.1).2.2.le.trans (ih h.2.2)

private theorem scaledCost_self (n : ℕ) (a : ℝ) (ha : 0 ≤ a) : scaledCost n a a = 0 := by
  have h : scaledPrimes n a a = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨_,hl,hr⟩ := (mem_scaledPrimes ha).mp hp
    exact (not_lt_of_ge hr) hl
  simp [scaledCost,h]

/-- The signed prime cost is exactly additive across the checked half-open chain. -/
theorem scaledCost_eq_rowSum {α : Type*} (left right : α → Endpt) {rows : List α}
    {a b : Endpt} (h : checkBandChain left right b a rows = true) (n : ℕ) :
    scaledCost n (endpoint a) (endpoint b) =
      (rows.map (fun r => scaledCost n (endpoint (left r)) (endpoint (right r)))).sum := by
  induction rows generalizing a with
  | nil =>
    change samePoint a b = true at h
    rw [samePoint_sound h]
    simpa only [List.map_nil,List.sum_nil] using scaledCost_self n (endpoint b) (endpoint_nonneg _)
  | cons r rows ih =>
    simp only [checkBandChain,Bool.and_eq_true] at h
    simp only [List.map_cons,List.sum_cons]
    rw [samePoint_sound h.1,scaledCost_split n (endpoint (left r)) (endpoint (right r)) (endpoint b)
      (endpoint_nonneg _) (chain_endpoint_le left right h.2.2) (validInterval_sound h.2.1).2.2.le,
      ih h.2.2]

theorem eventually_sum_rows_le {α : Type*} (rows : List α) (cost : α → ℕ → ℝ)
    (bound : α → ℝ)
    (h : ∀ r ∈ rows, ∀ ε > 0, ∀ᶠ n in atTop, cost r n ≤ bound r+ε)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (rows.map (fun r => cost r n)).sum ≤ (rows.map bound).sum+δ := by
  induction rows generalizing δ with
  | nil =>
    exact Eventually.of_forall (fun _ => by simpa using hδ.le)
  | cons r rows ih =>
    have hr := h r (List.mem_cons_self ..) (δ/2) (by positivity)
    have hs := ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) (δ/2) (by positivity)
    filter_upwards [hr, hs] with n h₁ h₂
    simp only [List.map_cons,List.sum_cons]
    linarith only [h₁,h₂]

/-- Above scaled radius one, equality to a fixed rational endpoint is
impossible for primes once the scale exceeds the endpoint numerator. -/
theorem prime_ne_scaled_endpoint {n p : ℕ} (hp : p.Prime) (x : Endpt)
    (hx : 1 < endpoint x) (hn : x.num < n) :
    (p : ℝ) ≠ endpoint x * (n : ℝ) := by
  intro he
  have hn0 : 0 < n := Nat.zero_le x.num |>.trans_lt hn
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hd : (x.den : ℝ) ≠ 0 := by
    intro hd
    unfold endpoint at hx
    rw [hd,div_zero] at hx
    linarith
  have hnum : 0 < x.num := by
    by_contra! hn'
    have hn'' : x.num = 0 := by omega
    simp only [endpoint,hn'',Nat.cast_zero,zero_div] at hx
    linarith
  have hpN : n < p := by
    have h := mul_lt_mul_of_pos_right hx hnR
    rw [← he,one_mul] at h
    exact_mod_cast h
  have heR : (p : ℝ)*x.den = (x.num : ℝ)*n := by
    rw [he,endpoint]
    field_simp
  have heN : p*x.den = x.num*n := by exact_mod_cast heR
  have hdiv : p ∣ x.num*n := heN ▸ dvd_mul_right p x.den
  rcases hp.dvd_mul.mp hdiv with h | h
  · exact Nat.not_dvd_of_pos_of_lt hnum (hn.trans hpN) h
  · exact Nat.not_dvd_of_pos_of_lt hn0 hpN h

private theorem shortRow_endpoints {r : ShortRow} (hr : r ∈ shortRows) :
    0 < endpoint r.a ∧ endpoint r.a < endpoint r.b ∧ 1 < endpoint r.b := by
  have h := List.all_eq_true.mp shortWindow_checked r hr
  have vals := (short_check_sound h).1
  obtain ⟨hda,_,hab⟩ := validInterval_sound vals
  unfold checkShortRow at h
  dsimp only at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have h₁ : 25*r.a.den ≤ r.a.num := h.1.1.1.1.1.2
  have hd : (0 : ℝ) < r.a.den := by exact_mod_cast hda
  have ha : 25 ≤ endpoint r.a := by
    unfold endpoint
    exact (le_div_iff₀ hd).mpr (by exact_mod_cast h₁)
  exact ⟨(by norm_num : (0 : ℝ) < 25).trans_le ha,hab,
    ((by norm_num : (1 : ℝ) < 25).trans_le ha).trans hab⟩

/-- The only remaining short-row arithmetic input is its open-room, per-prime bound. -/
def ShortWindowPointwise (C : ℝ) : Prop :=
  ∀ r ∈ shortRows, ∀ᶠ n : ℕ in atTop, ∀ p : ℕ,
    p.Prime → (p : ℝ)/(n : ℝ) ∈ Set.Ioo (endpoint r.a) (endpoint r.b) →
      signedPrimeExponent n p ≤ (n : ℝ)*shortAffineRate r ((p : ℝ)/n)+C

private theorem shortRow_rate {C : ℝ} (h : ShortWindowPointwise C)
    {r : ShortRow} (hr : r ∈ shortRows) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, scaledCost n (endpoint r.a) (endpoint r.b) ≤
      (∫ P in endpoint r.a..endpoint r.b, shortAffineRate r P)/3220+δ := by
  obtain ⟨ha,hab,hb⟩ := shortRow_endpoints hr
  apply scaledCost_rate_of_majorant (endpoint r.a) (endpoint r.b) ha hab.le
    (shortAffineRate r) (shortAffineRate_continuous r).continuousOn C _ hδ
  filter_upwards [h r hr, eventually_gt_atTop r.b.num] with n hn hn'
  intro p hp
  obtain ⟨hp,ha',hb'⟩ := (mem_scaledPrimes (endpoint_nonneg r.b)).mp hp
  have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_le r.b.num |>.trans_lt hn'
  have hb'' := lt_of_le_of_ne hb' (prime_ne_scaled_endpoint hp r.b hb hn')
  exact hn p hp ⟨(lt_div_iff₀ hnR).mpr ha',(div_lt_iff₀ hnR).mpr hb''⟩

theorem shortBelow31_rate_of_pointwise {C : ℝ} (h : ShortWindowPointwise C)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, scaledCost n 25 31 ≤ 1097/1840+δ := by
  have hs := eventually_sum_rows_le shortBelow31
    (fun r n => scaledCost n (endpoint r.a) (endpoint r.b))
    (fun r => (∫ P in endpoint r.a..endpoint r.b, shortAffineRate r P)/3220)
    (fun r hr => shortRow_rate h (List.mem_of_mem_take hr)) δ hδ
  filter_upwards [hs] with n hn
  have he := scaledCost_eq_rowSum ShortRow.a ShortRow.b shortBelow31_chain n
  norm_num [endpoint] at he
  rw [he]
  exact hn.trans (add_le_add_left shortBelow31_affine_integral_budget δ)

theorem shortAbove31_rate_of_pointwise {C : ℝ} (h : ShortWindowPointwise C)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, scaledCost n 31 46 ≤ 41353/25760+δ := by
  have hs := eventually_sum_rows_le shortAbove31
    (fun r n => scaledCost n (endpoint r.a) (endpoint r.b))
    (fun r => (∫ P in endpoint r.a..endpoint r.b, shortAffineRate r P)/3220)
    (fun r hr => shortRow_rate h (List.mem_of_mem_drop hr)) δ hδ
  filter_upwards [hs] with n hn
  have he := scaledCost_eq_rowSum ShortRow.a ShortRow.b shortAbove31_chain n
  norm_num [endpoint] at he
  rw [he]
  exact hn.trans (add_le_add_left shortAbove31_affine_integral_budget δ)

end OddZetaFour.G46.Arithmetic
