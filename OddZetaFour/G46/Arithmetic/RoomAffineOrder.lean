import OddZetaFour.G46.Arithmetic.RoomWallOrder

/-! The ordering of translated kernel walls, including the half-period fold,
stays fixed on each checked room. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate

private theorem neg_mem_signedRoomWalls {e : ℤ} (he : e ∈ signedRoomWalls) :
    -e ∈ signedRoomWalls := by
  simp only [signedRoomWalls, List.mem_cons, List.mem_append, List.mem_map] at he ⊢
  rcases he with (rfl | he) | ⟨a,ha,h⟩
  · simp
  · exact Or.inr ⟨e,he,rfl⟩
  · rw [← h, neg_neg]
    exact Or.inl (Or.inr ha)

theorem room_translated_wall_ne {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {P : ℝ} (hP : P ∈ Set.Ioo (endpoint a) (endpoint b))
    {e f : ℤ} (he : e ∈ signedRoomWalls) (hf : f ∈ signedRoomWalls) (hef : e < f)
    (i j : ℤ) : (e : ℝ)+i*P ≠ (f : ℝ)+j*P := by
  let k := (f-e).toNat
  have hk : k ∈ roomFrequencies := roomFrequency_of_walls he hf hef
  obtain ⟨hp,_,_,hhi⟩ := room_floor_data hc hP hk
  have hlo := room_floor_strict hc hP hk
  have hcast : (k : ℝ) = (f : ℝ)-e := by
    have hz : (k : ℤ) = f-e := Int.toNat_of_nonneg (by omega)
    exact_mod_cast hz
  intro h
  have hiff : ((i-j : ℤ) : ℝ) = (k : ℝ)/P := by
    rw [eq_div_iff hp.ne',hcast,Int.cast_sub,sub_mul]
    linarith
  rw [← hiff] at hlo hhi
  exact (by exact_mod_cast hlo : (roomFloor b k : ℤ) < i-j).not_ge
    (by have H : i-j < (roomFloor b k : ℤ)+1 := by exact_mod_cast hhi
        omega)

theorem room_translated_wall_order {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {P Q : ℝ} (hP : P ∈ Set.Ioo (endpoint a) (endpoint b))
    (hQ : Q ∈ Set.Ioo (endpoint a) (endpoint b))
    {e f : ℤ} (he : e ∈ signedRoomWalls) (hf : f ∈ signedRoomWalls)
    (i j : ℤ) :
    (e : ℝ)+i*P < (f : ℝ)+j*P ↔ (e : ℝ)+i*Q < (f : ℝ)+j*Q := by
  rcases lt_trichotomy e f with hef|rfl|hfe
  · exact (room_wall_order hc hP he hf hef i j).trans
      (room_wall_order hc hQ he hf hef i j).symm
  · have hpos (U : ℝ) (hU : U ∈ Set.Ioo (endpoint a) (endpoint b)) : 0 < U := by
      have h1 : 1 ∈ roomFrequencies := by decide +kernel
      exact (room_floor_data hc hU h1).1
    rw [add_lt_add_iff_left,add_lt_add_iff_left,
      mul_lt_mul_iff_of_pos_right (hpos P hP),mul_lt_mul_iff_of_pos_right (hpos Q hQ)]
  · have flip (U : ℝ) (hU : U ∈ Set.Ioo (endpoint a) (endpoint b)) :
        (e : ℝ)+i*U < (f : ℝ)+j*U ↔ ¬(f : ℝ)+j*U < (e : ℝ)+i*U := by
      have hne := room_translated_wall_ne hc hU hf he hfe j i
      exact ⟨fun h hh => (hh.trans h).false,
        fun h => (le_of_not_gt h).lt_of_ne hne.symm⟩
    exact (flip P hP).trans
      ((not_congr ((room_wall_order hc hP hf he hfe j i).trans
        (room_wall_order hc hQ hf he hfe j i).symm)).trans (flip Q hQ).symm)

theorem room_translated_wall_half_order {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {P Q : ℝ} (hP : P ∈ Set.Ioo (endpoint a) (endpoint b))
    (hQ : Q ∈ Set.Ioo (endpoint a) (endpoint b))
    {e : ℤ} (he : e ∈ signedRoomWalls) (i : ℤ) :
    ((e : ℝ)+i*P < P/2 ↔ (e : ℝ)+i*Q < Q/2) ∧
    (P/2 < (e : ℝ)+i*P ↔ Q/2 < (e : ℝ)+i*Q) := by
  have hn := neg_mem_signedRoomWalls he
  have h₁ (U : ℝ) : (e : ℝ)+i*U < U/2 ↔ (e : ℝ)+i*U < ((-e : ℤ) : ℝ)+(1-i : ℤ)*U := by
    push_cast
    rw [sub_mul,one_mul]
    constructor <;> intro h <;> linarith
  have h₂ (U : ℝ) : U/2 < (e : ℝ)+i*U ↔ ((-e : ℤ) : ℝ)+(1-i : ℤ)*U < (e : ℝ)+i*U := by
    push_cast
    rw [sub_mul,one_mul]
    constructor <;> intro h <;> linarith
  exact ⟨(h₁ P).trans ((room_translated_wall_order hc hP hQ he hn i (1-i)).trans (h₁ Q).symm),
    (h₂ P).trans ((room_translated_wall_order hc hP hQ hn he (1-i) i).trans (h₂ Q).symm)⟩

end OddZetaFour.G46.Arithmetic
