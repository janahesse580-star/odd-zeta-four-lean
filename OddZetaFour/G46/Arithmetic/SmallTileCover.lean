import OddZetaFour.G46.Certificate.Generated.ArithmeticTotal
import OddZetaFour.G46.Arithmetic.SmallReciprocalSum
import OddZetaFour.G46.Arithmetic.ShortWindowSummation

/-! The frozen small rooms cover every finite inverse-prime cutoff. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Certificate Finset Set

private theorem endpoints_equal_of_samePoint {a b : Endpt} (h : samePoint a b = true) :
    endpoint a = endpoint b := by
  obtain ⟨h₁,h₂⟩ := (of_decide_eq_true h : a.num=b.num ∧ a.den=b.den)
  unfold endpoint
  rw [h₁,h₂]

theorem chain_cover_Ico {α : Type*} (l r : α → Endpt)
    {xs : List α} {a b : Endpt} (h : checkBandChain l r b a xs = true)
    {x : ℝ} (ha : endpoint a ≤ x) (hb : x < endpoint b) :
    ∃ t ∈ xs, x ∈ Ico (endpoint (l t)) (endpoint (r t)) := by
  induction xs generalizing a with
  | nil =>
    change samePoint a b = true at h
    exact ((not_lt_of_ge (endpoints_equal_of_samePoint h ▸ ha)) hb).elim
  | cons y ys ih =>
    simp only [checkBandChain,Bool.and_eq_true] at h
    have h₀ := endpoints_equal_of_samePoint h.1
    by_cases hx : x < endpoint (r y)
    · exact ⟨y,List.mem_cons_self,⟨h₀ ▸ ha,hx⟩⟩
    · obtain ⟨z,hz,hz'⟩ := ih h.2.2 (le_of_not_gt hx)
      exact ⟨z,List.mem_cons_of_mem _ hz,hz'⟩

private def smallCutoffSplit (r : SmallRow) : Bool :=
  decide (11*r.b.num ≤ 9*r.b.den ∨ 9*r.a.den ≤ 11*r.a.num)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
theorem smallCutoffSplit_all : smallBandRows.all smallCutoffSplit = true := by
  decide +kernel

def smallTileLower (k : ℕ) (r : SmallRow) : ℝ :=
  1/((k : ℝ)+endpoint r.b)

def smallTileUpper (k : ℕ) (r : SmallRow) : ℝ :=
  1/((k : ℝ)+endpoint r.a)

private theorem smallCutoffSplit_real (r : SmallRow) (hr : r ∈ smallBandRows) :
    endpoint r.b ≤ 9/11 ∨ 9/11 ≤ endpoint r.a := by
  have hsplit := of_decide_eq_true (List.all_eq_true.mp smallCutoffSplit_all r hr)
  have hval := (small_check_sound (List.all_eq_true.mp smallBandRows_checked r hr)).1
  obtain ⟨ha,hb,_⟩ := validInterval_sound hval
  have ha' : (0 : ℝ) < r.a.den := by positivity
  have hb' : (0 : ℝ) < r.b.den := by positivity
  unfold endpoint
  rcases hsplit with hl | hh
  · left
    apply (div_le_div_iff₀ hb' (by norm_num : (0 : ℝ)<11)).mpr
    exact_mod_cast (show r.b.num*11 ≤ 9*r.b.den by omega)
  · right
    apply (div_le_div_iff₀ (by norm_num : (0 : ℝ)<11) ha').mpr
    exact_mod_cast (show 9*r.a.den ≤ r.a.num*11 by omega)

theorem smallReciprocalTile_cover (K : ℕ) {P : ℝ}
    (hP : P ∈ Ioc (1/(K : ℝ)) (11/20)) (hK : 2 ≤ K) :
    ∃ r ∈ smallBandRows, ∃ k ∈ Finset.Ico (smallStartLevel r) K,
      P ∈ Ioc (smallTileLower k r) (smallTileUpper k r) := by
  have hKR : (0 : ℝ) < K := by positivity
  have hP₀ : 0 < P := (by positivity : (0 : ℝ) < 1/(K : ℝ)).trans hP.1
  let τ : ℝ := 1/P
  let k : ℕ := ⌊τ⌋₊
  let u : ℝ := τ-(k : ℝ)
  have hτ₀ : 0 ≤ τ := by unfold τ; positivity
  have hk0 : (k : ℝ) ≤ τ := Nat.floor_le hτ₀
  have hk1 : τ < (k : ℝ)+1 := Nat.lt_floor_add_one _
  have hτlo : (20/11 : ℝ) ≤ τ := by
    have h := one_div_le_one_div_of_le hP₀ hP.2
    norm_num at h
    simpa only [τ,one_div] using h
  have hτhi : τ < (K : ℝ) := by
    unfold τ
    apply (div_lt_iff₀ hP₀).mpr
    exact mul_comm P (K : ℝ) ▸ (div_lt_iff₀ hKR).mp hP.1
  have hK' : k < K := by exact_mod_cast hk0.trans_lt hτhi
  have hkpos : 0 < k := by
    by_contra! h
    have h0 : k=0 := by omega
    rw [h0,Nat.cast_zero,zero_add] at hk1
    linarith only [hk1,hτlo]
  have hu : u ∈ Set.Ico (0 : ℝ) 1 := by
    change 0 ≤ τ-(k : ℝ) ∧ τ-(k : ℝ) < 1
    exact ⟨sub_nonneg.mpr hk0,by linarith only [hk1]⟩
  obtain ⟨r,hr,hu'⟩ := chain_cover_Ico SmallRow.a SmallRow.b smallBandRows_chain
    (x := u) (by simpa only [endpoint,Nat.cast_zero,zero_div] using hu.1)
    (by simpa only [endpoint,Nat.cast_one,div_one] using hu.2)
  have hvalid := (small_check_sound (List.all_eq_true.mp smallBandRows_checked r hr)).1
  have ha := (validInterval_sound hvalid).1
  have hkstart : smallStartLevel r ≤ k := by
    rw [smallStartLevel_eq r ha]
    split_ifs with H
    · have hsmall := (smallCutoffSplit_real r hr).resolve_right (not_le_of_gt H)
      by_contra! hk1'
      have h1 : k=1 := by omega
      have hh := hu'.2.trans_le hsmall
      unfold u at hh
      rw [h1,Nat.cast_one] at hh
      linarith only [hh,hτlo]
    · exact hkpos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hkpos
  have hleft : 0 < (k : ℝ)+endpoint r.a := add_pos_of_pos_of_nonneg hkR (endpoint_nonneg _)
  have hlo : (k : ℝ)+endpoint r.a ≤ τ := by
    have h := hu'.1
    dsimp [u] at h
    linarith only [h]
  have hhi : τ < (k : ℝ)+endpoint r.b := by
    have h := hu'.2
    dsimp [u] at h
    linarith only [h]
  refine ⟨r,hr,k,Finset.mem_Ico.mpr ⟨hkstart,hK'⟩,?_⟩
  have he : (1:ℝ)/τ = P := by simp [τ]
  change smallTileLower k r < P ∧ P ≤ smallTileUpper k r
  exact ⟨by rw [← he]; exact one_div_lt_one_div_of_lt (by positivity) hhi,
    by rw [← he]; exact one_div_le_one_div_of_le hleft hlo⟩

end OddZetaFour.G46.Arithmetic
