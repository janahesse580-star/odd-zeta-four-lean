import OddZetaFour.G46.Arithmetic.RoomWallOrder

/-! Integer wall-frequency isolation for the inverse-prime room sweep. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate

def smallWallFrequencies : List ℕ := roomFrequencies.filter (· ≤ 90)

private theorem smallWallSlopeBounds :
    signedRoomWalls.all (fun e => decide (-45 ≤ e ∧ e ≤ 45)) = true := by
  decide +kernel

theorem smallWallFrequency_of_endpoints {e f : ℤ} (he : e ∈ signedRoomWalls)
    (hf : f ∈ signedRoomWalls) (hef : e < f) :
    (f-e).toNat ∈ smallWallFrequencies := by
  have h₁ := of_decide_eq_true (List.all_eq_true.mp smallWallSlopeBounds e he)
  have h₂ := of_decide_eq_true (List.all_eq_true.mp smallWallSlopeBounds f hf)
  have h : (f-e).toNat ≤ 90 := by omega
  exact List.mem_filter.mpr ⟨roomFrequency_of_walls he hf hef, by simpa using h⟩

def smallRoomFloor (a : Endpt) (k : ℕ) : ℕ := k*a.num/a.den

def checkSmallRoomWalls (a b : Endpt) : Bool :=
  validInterval a b && decide (b.num ≤ b.den ∧ (11*b.num ≤ 9*b.den ∨ 9*a.den ≤ 11*a.num)) &&
    smallWallFrequencies.all (fun k =>
      let q := smallRoomFloor a k
      decide (0 < k ∧ q*a.den ≤ k*a.num ∧ k*b.num ≤ (q+1)*b.den))

theorem smallRoomFloor_bounds {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t : ℝ} (ht : t ∈ Set.Ioo (endpoint a) (endpoint b)) {k : ℕ} (hk : k ∈ smallWallFrequencies) :
    (smallRoomFloor a k : ℝ) < (k : ℝ)*t ∧ (k : ℝ)*t < (smallRoomFloor a k : ℝ)+1 := by
  simp only [checkSmallRoomWalls, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨ha,hb,_⟩ := validInterval_sound hc.1.1
  obtain ⟨hk0,hlo,hhi⟩ := of_decide_eq_true (List.all_eq_true.mp hc.2 k hk)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk0
  have haR : 0 < (a.den : ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b.den : ℝ) := by exact_mod_cast hb
  have hlo' : (smallRoomFloor a k : ℝ) ≤ (k : ℝ)*endpoint a := by
    rw [endpoint, ← mul_div_assoc, le_div_iff₀ haR]
    exact_mod_cast hlo
  have hhi' : (k : ℝ)*endpoint b ≤ (smallRoomFloor a k : ℝ)+1 := by
    rw [endpoint, ← mul_div_assoc, div_le_iff₀ hbR]
    exact_mod_cast hhi
  exact ⟨hlo'.trans_lt (mul_lt_mul_of_pos_left ht.1 hkR),
    (mul_lt_mul_of_pos_left ht.2 hkR).trans_le hhi'⟩

theorem smallRoomFloor_eq {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t : ℝ} (ht : t ∈ Set.Ioo (endpoint a) (endpoint b)) {k : ℕ} (hk : k ∈ smallWallFrequencies) :
    ⌊(k : ℝ)*t⌋ = (smallRoomFloor a k : ℤ) := by
  obtain ⟨hlo,hhi⟩ := smallRoomFloor_bounds hc ht hk
  exact Int.floor_eq_iff.mpr (by simpa only [Int.cast_natCast] using And.intro hlo.le hhi)

/-- Relative order of two affine walls of distinct slopes stays constant
on each checked open room, including the translated copies. -/
theorem smallRoom_wall_order {a b : Endpt} (hc : checkSmallRoomWalls a b = true)
    {t : ℝ} (ht : t ∈ Set.Ioo (endpoint a) (endpoint b)) {e f : ℤ}
    (he : e ∈ signedRoomWalls) (hf : f ∈ signedRoomWalls) (hef : e < f) (i j : ℤ) :
    (e : ℝ)*t+i < (f : ℝ)*t+j ↔ i-j ≤ (smallRoomFloor a (f-e).toNat : ℤ) := by
  let k := (f-e).toNat
  have hk : k ∈ smallWallFrequencies := smallWallFrequency_of_endpoints he hf hef
  have hcast : (k : ℝ) = (f : ℝ)-e := by
    have hz : (k : ℤ) = f-e := Int.toNat_of_nonneg (by omega)
    exact_mod_cast hz
  have hm : (e : ℝ)*t+i < (f : ℝ)*t+j ↔ ((i-j : ℤ) : ℝ) < (k : ℝ)*t := by
    rw [hcast, Int.cast_sub, sub_mul]
    constructor <;> intro h <;> linarith
  rw [hm]
  constructor
  · intro h
    rw [← smallRoomFloor_eq hc ht hk]
    exact Int.le_floor.mpr h.le
  · intro h
    exact (show ((i-j : ℤ) : ℝ) ≤ (smallRoomFloor a k : ℝ) by exact_mod_cast h).trans_lt
      (smallRoomFloor_bounds hc ht hk).1

end OddZetaFour.G46.Arithmetic
