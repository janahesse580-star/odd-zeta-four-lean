import OddZetaFour.G46.Arithmetic.SmallTileCover
import OddZetaFour.G46.Arithmetic.FiniteTileRate
import OddZetaFour.G46.Arithmetic.SmallPointwiseProfile
import OddZetaFour.G46.Arithmetic.SmallPrimeErrors
import OddZetaFour.G46.Arithmetic.AllFrequencyWalls
import OddZetaFour.G46.Stage3A

/-! The passage from affine room means to the signed small-prime band. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Certificate Filter Finset Set
open scoped Interval Topology

structure SmallAffineRoomProfile (r : SmallRow) where
  f : ℝ → ℝ
  g : ℝ → ℝ
  continuousF : Continuous f
  continuousG : Continuous g
  nonnegF : ∀ u ∈ Icc (endpoint r.a) (endpoint r.b), 0 ≤ f u
  nonnegG : ∀ u ∈ Icc (endpoint r.a) (endpoint r.b), 0 ≤ g u
  actualF : ∀ u ∈ Ioo (endpoint r.a) (endpoint r.b), smallPeriodicF u = f u
  actualG : ∀ u ∈ Ioo (endpoint r.a) (endpoint r.b), smallPeriodicG u = g u
  meanF : (∫ x in endpoint r.a..endpoint r.b,f x) =
    (endpoint r.b-endpoint r.a)*smallMidF r
  meanG : (∫ x in endpoint r.a..endpoint r.b,g x) =
    (endpoint r.b-endpoint r.a)*smallMidG r

def SmallAffineRoomProfiles : Prop :=
  ∀ r ∈ smallBandRows, Nonempty (SmallAffineRoomProfile r)

private theorem smallRow_order (r : SmallRow) (hr : r ∈ smallBandRows) :
    endpoint r.a ≤ endpoint r.b :=
  (validInterval_sound (small_check_sound (List.all_eq_true.mp smallBandRows_checked r hr)).1).2.2.le

private theorem smallTile_endpoints (r : SmallRow) (hr : r ∈ smallBandRows) (k : ℕ) (hk : 0 < k) :
    0 < smallTileLower k r ∧ smallTileLower k r ≤ smallTileUpper k r := by
  have hkp : (0 : ℝ) < k := by positivity
  have ha := add_pos_of_pos_of_nonneg hkp (endpoint_nonneg r.a)
  have hb := add_pos_of_pos_of_nonneg hkp (endpoint_nonneg r.b)
  refine ⟨one_div_pos.mpr hb,?_⟩
  apply one_div_le_one_div_of_le ha
  exact add_le_add_right (smallRow_order r hr) _

private theorem reciprocal_coordinate (r : SmallRow) (k : ℕ) (hk : 0 < k) {P : ℝ}
    (hP : P ∈ Icc (smallTileLower k r) (smallTileUpper k r)) :
    (1/P-(k : ℝ)) ∈ Icc (endpoint r.a) (endpoint r.b) := by
  have ha : 0 < (k : ℝ)+endpoint r.a := add_pos_of_pos_of_nonneg (by positivity) (endpoint_nonneg _)
  have hb : 0 < (k : ℝ)+endpoint r.b := add_pos_of_pos_of_nonneg (by positivity) (endpoint_nonneg _)
  have hp : 0 < P := (one_div_pos.mpr hb).trans_le hP.1
  have hlo : ((k : ℝ)+endpoint r.a)*P ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ ha).mp hP.2
  have hhi : 1 ≤ ((k : ℝ)+endpoint r.b)*P := by
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp hP.1
  have h₁ := (le_div_iff₀ hp).mpr hlo
  have h₂ := (div_le_iff₀ hp).mpr hhi
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

private theorem reciprocal_coordinate_open (r : SmallRow) (k : ℕ) (hk : 0 < k) {P : ℝ}
    (hP : P ∈ Ioo (smallTileLower k r) (smallTileUpper k r)) :
    (1/P-(k : ℝ)) ∈ Ioo (endpoint r.a) (endpoint r.b) := by
  have ha : 0 < (k : ℝ)+endpoint r.a := add_pos_of_pos_of_nonneg (by positivity) (endpoint_nonneg _)
  have hb : 0 < (k : ℝ)+endpoint r.b := add_pos_of_pos_of_nonneg (by positivity) (endpoint_nonneg _)
  have hp : 0 < P := (one_div_pos.mpr hb).trans hP.1
  have hlo : ((k : ℝ)+endpoint r.a)*P < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ ha).mp hP.2
  have hhi : 1 < ((k : ℝ)+endpoint r.b)*P := by
    rw [mul_comm]
    exact (div_lt_iff₀ hb).mp hP.1
  have h₁ := (lt_div_iff₀ hp).mpr hlo
  have h₂ := (div_lt_iff₀ hp).mpr hhi
  exact ⟨by linarith only [h₁],by linarith only [h₂]⟩

private def smallProfileTile (r : SmallRow) (hr : r ∈ smallBandRows) (pr : SmallAffineRoomProfile r)
    (k : ℕ) (hk : 0 < k) : PrimeRateTile where
  lo := smallTileLower k r
  hi := smallTileUpper k r
  rate := reciprocalTileMajorant pr.f pr.g k
  hLo := (smallTile_endpoints r hr k hk).1
  hOrd := (smallTile_endpoints r hr k hk).2
  continuous := reciprocalTileMajorant_continuousOn _ _ pr.continuousF pr.continuousG k
    (smallTile_endpoints r hr k hk).1
  nonneg := by
    intro P hP
    have hu := reciprocal_coordinate r k hk hP
    have hf := pr.nonnegF _ hu
    have hg := pr.nonnegG _ hu
    have hp := (smallTile_endpoints r hr k hk).1.le.trans hP.1
    unfold reciprocalTileMajorant
    positivity

end OddZetaFour.G46.Arithmetic

namespace OddZetaFour.G46.Arithmetic

open Certificate Filter Finset Set
open scoped Interval Topology

private def smallProfileSeries (r : SmallRow) (hr : r ∈ smallBandRows)
    (pr : SmallAffineRoomProfile r) (K : ℕ) : List PrimeRateTile :=
  (List.range (K-smallStartLevel r)).map (fun j =>
    smallProfileTile r hr pr (smallStartLevel r+j)
      ((smallStartLevel_pos r).trans_le (Nat.le_add_right _ _)))

private def smallProfileTiles (h : SmallAffineRoomProfiles) (K : ℕ) : List PrimeRateTile :=
  smallBandRows.attach.flatMap (fun r =>
    smallProfileSeries r.val r.property (h r.val r.property).some K)

private theorem sum_map_flatMap {α β : Type*} (xs : List α) (f : α → List β) (g : β → ℝ) :
    ((xs.flatMap f).map g).sum = (xs.map (fun x => ((f x).map g).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,ih]

private theorem smallProfileSeries_budget (r : SmallRow) (hr : r ∈ smallBandRows)
    (pr : SmallAffineRoomProfile r) (K : ℕ) :
    ((smallProfileSeries r hr pr K).map PrimeRateTile.budget).sum ≤ (r.upperUnits : ℝ)/10^18 := by
  let B (k : ℕ) := (∫ P in smallTileLower k r..smallTileUpper k r,
    reciprocalTileMajorant pr.f pr.g k P)/3220
  have h := small_row_reciprocal_budget (List.all_eq_true.mp smallBandRows_checked r hr)
    pr.f pr.g pr.continuousF pr.continuousG pr.nonnegF pr.nonnegG pr.meanF pr.meanG K
  change (∑ k ∈ Finset.Ico (smallStartLevel r) K,B k) ≤ _ at h
  rw [sum_Ico_eq_sum_range] at h
  unfold smallProfileSeries
  rw [List.map_map]
  change (((List.range (K-smallStartLevel r)).map
    (fun j => B (smallStartLevel r+j))).sum) ≤ _
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simpa only [Nat.add_comm] using h

private theorem small_amount_sum (rows : List SmallRow) :
    (rows.map (fun r => (r.upperUnits : ℝ)/10^18)).sum = (smallUnits rows : ℝ)/10^18 := by
  unfold smallUnits
  induction rows with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih,Nat.cast_add,add_div]

theorem smallProfileTiles_budget (h : SmallAffineRoomProfiles) (K : ℕ) :
    ((smallProfileTiles h K).map PrimeRateTile.budget).sum ≤ smallBudget := by
  unfold smallProfileTiles
  rw [sum_map_flatMap]
  calc
    _ ≤ (smallBandRows.attach.map (fun r => (r.val.upperUnits : ℝ)/10^18)).sum := by
      apply list_map_sum_le_of_le
      intro r _
      exact smallProfileSeries_budget r.val r.property (h r.val r.property).some K
    _ = (smallBandRows.map (fun r => (r.upperUnits : ℝ)/10^18)).sum := by
      rw [List.map_subtype (g := fun r : SmallRow => (r.upperUnits : ℝ)/10^18) (fun _ _ => rfl),
        List.unattach_attach]
    _ = smallBudget := by
      rw [small_amount_sum]
      simp only [smallBudget,upperRat,Rat.cast_divInt,Int.cast_natCast,Nat.cast_pow,Nat.cast_ofNat]
      congr 1 <;> norm_num

end OddZetaFour.G46.Arithmetic

namespace OddZetaFour.G46.Arithmetic

open Certificate Filter Finset Set
open scoped Interval Topology

private def smallTileUpperRat (k : ℕ) (r : SmallRow) : ℚ :=
  1/((k : ℚ)+(r.a.num : ℚ)/r.a.den)

private theorem smallTileUpperRat_cast (k : ℕ) (r : SmallRow) :
    (smallTileUpperRat k r : ℝ) = smallTileUpper k r := by
  unfold smallTileUpperRat smallTileUpper endpoint
  push_cast
  rfl

private def smallTileWalls (K : ℕ) : Finset ℚ :=
  (smallBandRows.flatMap (fun r => (List.range K).map (fun k => smallTileUpperRat k r))).toFinset

private theorem smallTileUpper_in_walls {K k : ℕ} {r : SmallRow}
    (hr : r ∈ smallBandRows) (hk : k < K) :
    smallTileUpperRat k r ∈ smallTileWalls K := by
  classical
  unfold smallTileWalls
  apply List.mem_toFinset.mpr
  exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩

private def smallTileWallPrimes (K n : ℕ) : Finset ℕ :=
  scaledPrimes n (1/(K : ℝ)) (11/20) ∩ frequencyWallPrimes (smallTileWalls K) n

private theorem smallTileWallPrimes_rate_zero (K : ℕ) :
    Tendsto (fun n : ℕ => (∑ p ∈ smallTileWallPrimes K n,
      primeExponent n p*Real.log p)/normalizer n) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (all_frequencyWallCost_tendsto_zero (smallTileWalls K))
  · filter_upwards with n
    apply div_nonneg _ (by unfold normalizer; positivity)
    apply sum_nonneg
    intro p hp
    have hpr := ((mem_scaledPrimes (by norm_num : (0 : ℝ) ≤ 11/20)).mp (mem_inter.mp hp).1).1
    exact mul_nonneg (primeExponent_nonneg n p)
      (Real.log_nonneg (by exact_mod_cast hpr.one_le))
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (by unfold normalizer; positivity)
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_inter.mp hp).2) ?_
    intro p hp _
    have hpr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    exact mul_nonneg (primeExponent_nonneg n p)
      (Real.log_nonneg (by exact_mod_cast hpr.one_le))

private theorem small_tile_prime_layer (K n p : ℕ) (hK : 2 ≤ K)
    (hn : 140*K^2 < n) (hp : p ∈ scaledPrimes n (1/(K : ℝ)) (11/20)) :
    p.Prime ∧ 2 < p ∧ 140*n < p^2 ∧ n ≤ p*K := by
  obtain ⟨hpr,hcut,_⟩ := (mem_scaledPrimes (by norm_num : (0 : ℝ) ≤ 11/20)).mp hp
  have hKR : (0 : ℝ) < K := by positivity
  have hx : (n : ℝ) < (p : ℝ)*K := by
    apply (div_lt_iff₀ hKR).mp
    calc
      _ = (1/(K : ℝ))*(n : ℝ) := by ring
      _ < _ := hcut
  have hl : n < p*K := by exact_mod_cast hx
  have h2 : 2*K ≤ 140*K^2 := by
    simpa only [pow_two,mul_assoc] using Nat.mul_le_mul_right K (show 2 ≤ 140*K by omega)
  have hne : 2 < p := by
    by_contra! h
    have hb : p*K ≤ 2*K := Nat.mul_le_mul_right K h
    omega
  have hnpos : 0 < n := (Nat.zero_le _).trans_lt hn
  have hs : 140*n*K^2 < p^2*K^2 := calc
    _ = (140*K^2)*n := by ring
    _ < n*n := Nat.mul_lt_mul_of_pos_right hn hnpos
    _ ≤ (p*K)*(p*K) := Nat.mul_le_mul hl.le hl.le
    _ = _ := by ring
  exact ⟨hpr,hne,lt_of_mul_lt_mul_right' hs,hl.le⟩

end OddZetaFour.G46.Arithmetic

namespace OddZetaFour.G46.Arithmetic

open Certificate Filter Finset Set
open scoped Interval Topology

theorem small_cutoff_rate_of_room_profiles (h : SmallAffineRoomProfiles)
    (K : ℕ) (hK : 2 ≤ K) :
    IsBandRate (1/(K : ℝ)) (11/20) smallBudget := by
  intro δ hδ
  let S (n : ℕ) := scaledPrimes n (1/(K : ℝ)) (11/20)
  let E (n : ℕ) := smallTileWallPrimes K n
  let tiles := smallProfileTiles h K
  have hC : 0 ≤ smallPointwiseError K := by unfold smallPointwiseError; positivity
  have cover : ∀ᶠ n : ℕ in atTop, ∀ p ∈ S n, p ∉ E n →
      ∃ t ∈ tiles, p ∈ scaledPrimes n t.lo t.hi ∧
        signedPrimeExponent n p ≤ t.weight (smallPointwiseError K) n p := by
    filter_upwards [eventually_gt_atTop (140*K^2)] with n hn p hp he
    obtain ⟨hpr,hp2,hsq,hcut⟩ := small_tile_prime_layer K n p hK hn hp
    letI : Fact p.Prime := ⟨hpr⟩
    have hn0 : 0 < n := (Nat.zero_le _).trans_lt hn
    have hnR : (0 : ℝ) < n := by positivity
    have hpS := (mem_scaledPrimes (by norm_num : (0 : ℝ) ≤ 11/20)).mp hp
    let P : ℝ := (p : ℝ)/n
    have hP : P ∈ Ioc (1/(K : ℝ)) (11/20) :=
      ⟨(lt_div_iff₀ hnR).mpr hpS.2.1,(div_le_iff₀ hnR).mpr hpS.2.2⟩
    obtain ⟨r,hr,k,hk,hPr⟩ := smallReciprocalTile_cover K hP hK
    obtain ⟨hks,hkK⟩ := Finset.mem_Ico.mp hk
    have hk0 : 0 < k := (smallStartLevel_pos r).trans_le hks
    have hPne : P ≠ smallTileUpper k r := by
      intro hy
      apply he
      apply mem_inter.mpr
      refine ⟨hp,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hpr⟩,?_⟩⟩
      · have hnR₀ : (0 : ℝ) ≤ n := hnR.le
        have hpR : (p : ℝ) ≤ 140*(n : ℝ) := hpS.2.2.trans
          (mul_le_mul_of_nonneg_right (by norm_num : (11/20 : ℝ) ≤ 140) hnR₀)
        exact_mod_cast hpR
      · have hyR : (((p : ℚ)/(n : ℚ) : ℚ) : ℝ) = (smallTileUpperRat k r : ℝ) := by
          rw [smallTileUpperRat_cast]
          push_cast
          exact hy
        have hyQ : (p : ℚ)/(n : ℚ) = smallTileUpperRat k r := Rat.cast_injective hyR
        rw [hyQ]
        exact smallTileUpper_in_walls hr hkK
    have hPo : P ∈ Ioo (smallTileLower k r) (smallTileUpper k r) :=
      ⟨hPr.1,lt_of_le_of_ne hPr.2 hPne⟩
    let pr := (h r hr).some
    let t := smallProfileTile r hr pr k hk0
    have ht : t ∈ tiles := by
      apply List.mem_flatMap.mpr
      refine ⟨⟨r,hr⟩,by simp,?_⟩
      apply List.mem_map.mpr
      have heq : smallStartLevel r+(k-smallStartLevel r)=k := by omega
      have hj : k-smallStartLevel r < K-smallStartLevel r := by omega
      refine ⟨k-smallStartLevel r,List.mem_range.mpr hj,?_⟩
      simp only [heq,t,pr]
    have htP : p ∈ scaledPrimes n t.lo t.hi := by
      apply (mem_scaledPrimes (t.hLo.le.trans t.hOrd)).mpr
      exact ⟨hpr,(lt_div_iff₀ hnR).mp hPr.1,(div_le_iff₀ hnR).mp hPr.2⟩
    refine ⟨t,ht,htP,?_⟩
    have hU := reciprocal_coordinate_open r k hk0 hPo
    let u := 1/P-(k : ℝ)
    have heq : u+((k : ℤ) : ℝ) = 1/P := by unfold u; push_cast; ring
    have hF := smallPeriodicF_add_int u (k : ℤ)
    have hG := smallPeriodicG_add_int u (k : ℤ)
    rw [heq, pr.actualF _ hU] at hF
    rw [heq, pr.actualG _ hU] at hG
    have hmain := smallActual_le_periodicProfile n p K hn0 hp2 hsq hcut
    change signedPrimeExponent n p ≤ (n : ℝ)*t.rate P+smallPointwiseError K
    change signedPrimeExponent n p ≤ (n : ℝ)*
      reciprocalTileMajorant smallPeriodicF smallPeriodicG 0 P+smallPointwiseError K at hmain
    change signedPrimeExponent n p ≤ (n : ℝ)*
      reciprocalTileMajorant pr.f pr.g k P+smallPointwiseError K
    unfold reciprocalTileMajorant at hmain ⊢
    simp only [Nat.cast_zero,sub_zero,hF,hG,u] at hmain
    exact hmain
  have hsum := finite_tile_rate (1/(K : ℝ)) (11/20) (by norm_num) tiles _
    hC E (fun _ _ hp => (mem_inter.mp hp).1) (smallTileWallPrimes_rate_zero K) cover δ hδ
  filter_upwards [hsum] with n hn
  exact hn.trans (add_le_add (smallProfileTiles_budget h K) le_rfl)

theorem small_band_rate_of_room_profiles (h : SmallAffineRoomProfiles) :
    IsBandRate 0 (11/20) smallBudget := by
  intro δ hδ
  let K : ℕ := max 2 ⌈(3 : ℝ)/δ⌉₊
  have hK : 2 ≤ K := le_max_left _ _
  have hKR : (0 : ℝ) < K := by positivity
  have hceil : (3 : ℝ)/δ ≤ K := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right (2 : ℕ) ⌈(3 : ℝ)/δ⌉₊))
  have hδK : (1 : ℝ)/K ≤ δ/3 := by
    have H := (div_le_iff₀ hδ).mp hceil
    apply (div_le_iff₀ hKR).mpr
    linarith only [H]
  have ha : (0 : ℝ) < 1/K := by positivity
  have ha' : (1 : ℝ)/K ≤ 11/20 :=
    (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hK)).trans
      (by norm_num)
  have h₁ := tiny_signed_cost_rate (1/(K : ℝ)) ha (ha'.trans (by norm_num))
    (δ/3) (by positivity)
  have h₂ := small_cutoff_rate_of_room_profiles h K hK (δ/3) (by positivity)
  filter_upwards [h₁,h₂] with n h₁ h₂
  rw [scaledCost_split n 0 (1/(K : ℝ)) (11/20) ha.le ha' ha.le]
  have hh : (980/3220 : ℝ)*(1/(K : ℝ)) ≤ 1/(K : ℝ) := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right (by norm_num : (980/3220 : ℝ) ≤ 1) ha.le)
  linarith only [h₁,h₂,hδK,hh]

end OddZetaFour.G46.Arithmetic
