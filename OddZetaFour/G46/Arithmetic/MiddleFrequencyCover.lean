import OddZetaFour.G46.Arithmetic.MiddleRoomWalls
import OddZetaFour.G46.Arithmetic.MiddleWindowSummation
import Mathlib.Data.List.Nodup

/-! The middle partition contains precisely the reduced crossing frequencies
of the frozen wall intercepts. Counting reduced pairs avoids a division test
for every room and every intercept. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate

private def frequencyNumerator (k : ℕ) : Bool :=
  decide (1 ≤ k ∧ k ≤ 54) ||
  ([57,58,59,60,61,62,63,64,65,66,67,68,70,71,72,73,74,75,76,82,83,84,85,86,87,88,89,90,140]
    : List ℕ).contains k

private theorem frequencyNumerator_spec (k : ℕ) :
    frequencyNumerator k = true ↔ k ∈ roomFrequencies := by
  simp [frequencyNumerator, roomFrequencies, List.mem_map, List.mem_range, Nat.succ_eq_add_one]
  constructor
  · rintro (⟨h₁,h₂⟩ | h)
    · left
      exact ⟨k-1, by omega, by omega⟩
    · exact Or.inr h
  · rintro (⟨i,hi,rfl⟩ | h)
    · left
      omega
    · exact Or.inr h

private def frequencyPairValid (k q : ℕ) : Bool :=
  decide (0 < q ∧ 11*q ≤ 20*k ∧ k ≤ 25*q ∧ k.gcd q = 1)

private def middleFrequencyDenominators (k : ℕ) : List ℕ :=
  (List.range (20*k/11+1)).filter (frequencyPairValid k)

private theorem mem_middleFrequencyDenominators (k q : ℕ) :
    q ∈ middleFrequencyDenominators k ↔
      0 < q ∧ 11*q ≤ 20*k ∧ k ≤ 25*q ∧ k.gcd q = 1 := by
  simp only [middleFrequencyDenominators, List.mem_filter, List.mem_range,
    frequencyPairValid, decide_eq_true_eq]
  constructor
  · exact And.right
  · intro H
    exact ⟨Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by decide : 0 < 11)).2 (by
      simpa [Nat.mul_comm] using H.2.1)), H⟩

private def middleFrequencyPairsAt (k : ℕ) : List (ℕ × ℕ) :=
  (middleFrequencyDenominators k).map (fun q => (k,q))

/-- Canonical numerator and denominator of each possible wall frequency. -/
def middleFrequencyPairs : List (ℕ × ℕ) :=
  roomFrequencies.flatMap middleFrequencyPairsAt

theorem mem_middleFrequencyPairs (k q : ℕ) :
    (k,q) ∈ middleFrequencyPairs ↔ k ∈ roomFrequencies ∧
      0 < q ∧ 11*q ≤ 20*k ∧ k ≤ 25*q ∧ k.gcd q = 1 := by
  simp [middleFrequencyPairs, middleFrequencyPairsAt, mem_middleFrequencyDenominators,
    List.mem_flatMap, List.mem_map, and_assoc]

private theorem roomFrequencies_nodup : roomFrequencies.Nodup := by decide +kernel

theorem middleFrequencyPairs_nodup : middleFrequencyPairs.Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro k _
    exact (List.nodup_range.filter _).map (Prod.mk_right_injective k)
  · apply roomFrequencies_nodup.imp
    intro a b h x ha hb
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,_,he⟩ := List.mem_map.mp hb
    exact h (congrArg Prod.fst he).symm

private def frequencyCheck (r : MiddleRow) : Bool :=
  frequencyNumerator r.leftNum && frequencyPairValid r.leftNum r.leftDen

private theorem frequencyCheck_sound {r : MiddleRow} (h : frequencyCheck r = true) :
    (r.leftNum,r.leftDen) ∈ middleFrequencyPairs := by
  simp only [frequencyCheck, Bool.and_eq_true] at h
  exact (mem_middleFrequencyPairs _ _).2
    ⟨(frequencyNumerator_spec _).1 h.1, of_decide_eq_true h.2⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem frequencies_count : middleFrequencyPairs.length = 3870 := by
  decide +kernel

private theorem group000_card_checked :
    middleGroup000.length = 512 ∧ middleGroup000.all frequencyCheck = true := by decide +kernel
private theorem group001_card_checked :
    middleGroup001.length = 512 ∧ middleGroup001.all frequencyCheck = true := by decide +kernel
private theorem group002_card_checked :
    middleGroup002.length = 512 ∧ middleGroup002.all frequencyCheck = true := by decide +kernel
private theorem group003_card_checked :
    middleGroup003.length = 512 ∧ middleGroup003.all frequencyCheck = true := by decide +kernel
private theorem group004_card_checked :
    middleGroup004.length = 512 ∧ middleGroup004.all frequencyCheck = true := by decide +kernel
private theorem group005_card_checked :
    middleGroup005.length = 512 ∧ middleGroup005.all frequencyCheck = true := by decide +kernel
private theorem group006_card_checked :
    middleGroup006.length = 512 ∧ middleGroup006.all frequencyCheck = true := by decide +kernel
private theorem group007_card_checked :
    middleGroup007.length = 285 ∧ middleGroup007.all frequencyCheck = true := by decide +kernel

theorem middleFrequencyCheck_all :
    middleBandRows.all frequencyCheck = true := by
  simp only [middleBandRows, List.flatten_cons, List.flatten_nil, List.append_nil, List.all_append,
    group000_card_checked.2, group001_card_checked.2, group002_card_checked.2,
    group003_card_checked.2, group004_card_checked.2, group005_card_checked.2,
    group006_card_checked.2, group007_card_checked.2, Bool.and_true]

private theorem middleBandRows_length : middleBandRows.length = 3869 := by
  simp only [middleBandRows, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
    group000_card_checked.1, group001_card_checked.1, group002_card_checked.1,
    group003_card_checked.1, group004_card_checked.1, group005_card_checked.1,
    group006_card_checked.1, group007_card_checked.1]

private def endptPair (e : Endpt) : ℕ × ℕ := (e.num,e.den)

private noncomputable def pairEndpoint (v : ℕ × ℕ) : ℝ := (v.1 : ℝ)/v.2

/-- Endpoints in a checked chain are listed exactly once, in increasing order. -/
private theorem chain_boundaries_pairwise {α : Type*} (left right : α → Endpt)
    {rows : List α} {a b : Endpt} (ok : checkBandChain left right b a rows = true) :
    ((rows.map (endptPair ∘ left)) ++ [endptPair b]).Pairwise
      (fun x y => pairEndpoint x < pairEndpoint y) := by
  induction rows generalizing a with
  | nil => simp
  | cons r rs ih =>
    simp only [checkBandChain, Bool.and_eq_true] at ok
    simp only [List.map_cons, List.cons_append, List.pairwise_cons]
    refine ⟨?_,ih ok.2.2⟩
    intro v hv
    have hlt := (validInterval_sound ok.2.1).2.2
    change endpoint (left r) < pairEndpoint v
    rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
      exact hlt.trans_le (chain_row_bounds left right ok.2.2 hs).1
    · obtain rfl := List.mem_singleton.mp hv
      exact hlt.trans_le (chain_endpoint_le left right ok.2.2)

private def middleBoundaryPairs : List (ℕ × ℕ) :=
  middleBandRows.map (endptPair ∘ middleLeft) ++ [(25,1)]

private theorem middleBoundaryPairs_nodup : middleBoundaryPairs.Nodup :=
  (chain_boundaries_pairwise middleLeft middleRight middleBandRows_chain).imp
    (fun h e => (ne_of_lt h) (congrArg pairEndpoint e))

theorem middleBoundaryPairs_set_eq :
    middleBoundaryPairs.toFinset = middleFrequencyPairs.toFinset := by
  apply Finset.eq_of_subset_of_card_le
  · intro pair hp
    rw [List.mem_toFinset] at hp ⊢
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
      exact frequencyCheck_sound (List.all_eq_true.mp middleFrequencyCheck_all _ hr)
    · obtain rfl := List.mem_singleton.mp hp
      decide +kernel
  · rw [List.toFinset_card_of_nodup middleBoundaryPairs_nodup,
      List.toFinset_card_of_nodup middleFrequencyPairs_nodup, frequencies_count]
    simp [middleBoundaryPairs, middleBandRows_length]

private theorem boundary_not_in_open_room {α : Type*} (left right : α → Endpt)
    {rows : List α} {a b : Endpt} (ok : checkBandChain left right b a rows = true)
    {r : α} (hr : r ∈ rows) {v : ℕ × ℕ}
    (hv : v ∈ rows.map (endptPair ∘ left) ++ [endptPair b]) :
    pairEndpoint v ∉ Set.Ioo (endpoint (left r)) (endpoint (right r)) := by
  induction rows generalizing a with
  | nil => simp at hr
  | cons t ts ih =>
    simp only [checkBandChain, Bool.and_eq_true] at ok
    simp only [List.mem_cons] at hr
    simp only [List.map_cons, List.cons_append, List.mem_cons] at hv
    rcases hr with rfl | hr
    · rcases hv with rfl | hv
      · exact fun h => (lt_irrefl _) h.1
      · intro H
        have hge : endpoint (right r) ≤ pairEndpoint v := by
          rcases List.mem_append.mp hv with hv | hv
          · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
            exact (chain_row_bounds left right ok.2.2 hs).1
          · obtain rfl := List.mem_singleton.mp hv
            exact chain_endpoint_le left right ok.2.2
        exact (not_lt_of_ge hge) H.2
    · rcases hv with rfl | hv
      · intro H
        exact (not_lt_of_ge ((validInterval_sound ok.2.1).2.2.le.trans
          (chain_row_bounds left right ok.2.2 hr).1)) H.1
      · exact ih ok.2.2 hr hv

private def dividesCheck (k : ℕ) : Bool :=
  (List.range (k+1)).all (fun d =>
    if d = 0 || k % d != 0 then true else frequencyNumerator d)

private theorem frequencies_divides_checked : roomFrequencies.all dividesCheck = true := by
  decide +kernel

theorem mem_roomFrequencies_of_dvd {k d : ℕ} (hk : k ∈ roomFrequencies)
    (hd : d ∣ k) (hd₀ : 0 < d) (hk₀ : 0 < k) : d ∈ roomFrequencies := by
  have hd' := List.all_eq_true.mp (List.all_eq_true.mp frequencies_divides_checked _ hk) d
    (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hk₀ hd)))
  rw [ite_eq_right] at hd'
  · exact (frequencyNumerator_spec _).1 hd'
  · simp [hd₀.ne', Nat.mod_eq_zero_of_dvd hd]

theorem middle_frequency_not_in_room {r : MiddleRow} (hr : r ∈ middleBandRows)
    {k q : ℕ} (hk : k ∈ roomFrequencies) (hq : 0 < q) :
    (k : ℝ)/q ∉ Set.Ioo (endpoint (middleLeft r)) (endpoint (middleRight r)) := by
  intro h
  have ht := chain_row_bounds middleLeft middleRight middleBandRows_chain hr
  have hlo : (11/20 : ℝ) < (k : ℝ)/q := by
    apply lt_of_le_of_lt _ h.1
    simpa [endpoint] using ht.1
  have hhi : (k : ℝ)/q < 25 := by
    apply lt_of_lt_of_le h.2
    simpa [endpoint] using ht.2
  have hk₀ : 0 < k := by
    by_contra!
    norm_num [Nat.eq_zero_of_le_zero this] at hlo
  let g := k.gcd q
  let a := k/g
  let b := q/g
  have ha : a*g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb : b*g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hk₀
  have hb₀ : 0 < b := Nat.div_gcd_pos_of_pos_right _ hq
  have hEq : (a : ℝ)/b = (k : ℝ)/q := by
    have hcastA : (a : ℝ)*(g : ℝ) = k := by exact_mod_cast ha
    have hcastB : (b : ℝ)*(g : ℝ) = q := by exact_mod_cast hb
    rw [← hcastA, ← hcastB]
    have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    exact (mul_div_mul_right (a : ℝ) (b : ℝ) hgr).symm
  have hamin : 11*b ≤ 20*a := by
    have hh : (11/20 : ℝ) ≤ (a : ℝ)/b := hEq ▸ hlo.le
    have h' := (le_div_iff₀ (show 0 < (b : ℝ) by exact_mod_cast hb₀)).mp hh
    exact_mod_cast (show (11 : ℝ)*b ≤ 20*a by linarith)
  have hamax : a ≤ 25*b := by
    have hh : (a : ℝ)/b ≤ 25 := hEq ▸ hhi.le
    exact_mod_cast (div_le_iff₀ (show 0 < (b : ℝ) by exact_mod_cast hb₀)).mp hh
  have hcop : a.gcd b = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_left hk₀
  have hapos : 0 < a := Nat.div_gcd_pos_of_pos_left _ hk₀
  have hpa : (a,b) ∈ middleFrequencyPairs := (mem_middleFrequencyPairs a b).2
    ⟨mem_roomFrequencies_of_dvd hk ⟨g,ha.symm⟩ hapos hk₀,hb₀,hamin,hamax,hcop⟩
  have hmem : (a,b) ∈ middleBoundaryPairs := by
    rw [← List.mem_toFinset, middleBoundaryPairs_set_eq, List.mem_toFinset]
    exact hpa
  apply boundary_not_in_open_room middleLeft middleRight middleBandRows_chain hr hmem
  change (a : ℝ)/b ∈ _
  simpa only [hEq] using h

theorem middle_room_frequencies_checked {r : MiddleRow} (hr : r ∈ middleBandRows) :
    checkMiddleRoomWalls r = true := by
  let a := middleLeft r
  let b := middleRight r
  have ok := checkedFastMiddle_row middleBandRows_checked hr
  have hv := (middle_check_sound ok).1
  obtain ⟨had,hbd,hab⟩ := validInterval_sound hv
  have ha : 0 < a.num := by
    have H := frequencyCheck_sound (List.all_eq_true.mp middleFrequencyCheck_all _ hr)
    have hh := (mem_middleFrequencyPairs r.leftNum r.leftDen).1 H
    change 0 < r.leftNum
    omega
  have hb : 0 < b.num := by
    have h' : 0 < endpoint a := div_pos (by exact_mod_cast ha) (by exact_mod_cast had)
    have hb' := h'.trans hab
    by_contra! hzero
    have hzero' : (middleRight r).num = 0 := Nat.eq_zero_of_le_zero hzero
    simp [endpoint, hzero'] at hb'
  change checkRoomFrequencies a b = true
  simp only [checkRoomFrequencies, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hv,ha⟩,List.all_eq_true.mpr ?_⟩
  intro k hk
  let K := roomFloor b k
  have hk₀ : 0 < k := by
    have hh := (frequencyNumerator_spec k).2 hk
    by_contra!
    simp [Nat.eq_zero_of_le_zero this,frequencyNumerator] at hh
  have hlow : K*b.num ≤ k*b.den := Nat.div_mul_le_self _ _
  have hstrict : k*b.den < (K+1)*b.num := by
    have h := (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self K)
    exact h
  refine decide_eq_true ⟨hk₀,hlow,?_⟩
  by_contra! h
  apply middle_frequency_not_in_room hr hk (Nat.succ_pos K)
  have hadR : 0 < (a.den : ℝ) := by exact_mod_cast had
  have hbdR : 0 < (b.den : ℝ) := by exact_mod_cast hbd
  have hKR : 0 < ((K : ℝ)+1) := by positivity
  constructor
  · exact (div_lt_div_iff₀ hadR (show 0 < ((K+1 : ℕ) : ℝ) by positivity)).2 (by
      exact_mod_cast (show a.num*(K+1) < k*a.den by simpa [Nat.mul_comm] using h))
  · exact (div_lt_div_iff₀ (show 0 < ((K+1 : ℕ) : ℝ) by positivity) hbdR).2 (by
      exact_mod_cast (show k*b.den < b.num*(K+1) by simpa [Nat.mul_comm] using hstrict))

end OddZetaFour.G46.Arithmetic
