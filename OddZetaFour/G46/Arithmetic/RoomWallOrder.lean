import OddZetaFour.G46.Arithmetic.ShortWindowRate

/-! Exact crossing-frequency checks for the frozen short and large prime rooms. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate

def signedRoomWalls : List ℤ := 0 :: endpoints ++ endpoints.map Neg.neg

/-- Positive differences of wall intercepts, with the factorial cutoff. -/
def roomFrequencies : List ℕ := (List.range 54).map Nat.succ ++
  [57,58,59,60,61,62,63,64,65,66,67,68,70,71,72,73,74,75,76,82,83,84,85,86,87,88,89,90,140]

private theorem roomFrequencies_complete : signedRoomWalls.all (fun e =>
    signedRoomWalls.all (fun f => decide (e < f → (f-e).toNat ∈ roomFrequencies))) = true := by
  decide +kernel

theorem roomFrequency_of_walls {e f : ℤ} (he : e ∈ signedRoomWalls)
    (hf : f ∈ signedRoomWalls) (hef : e < f) :
    (f-e).toNat ∈ roomFrequencies :=
  (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp roomFrequencies_complete e he) f hf)) hef

def roomFloor (b : Endpt) (k : ℕ) : ℕ := k*b.den / b.num

def checkRoomFrequencies (a b : Endpt) : Bool :=
  validInterval a b && decide (0 < a.num) &&
    roomFrequencies.all (fun k =>
      let q := roomFloor b k
      decide (0 < k ∧ q*b.num ≤ k*b.den ∧ k*a.den ≤ (q+1)*a.num))

theorem room_floor_data {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {P : ℝ} (hP : P ∈ Set.Ioo (endpoint a) (endpoint b)) {k : ℕ} (hk : k ∈ roomFrequencies) :
    0 < P ∧ 0 < k ∧ (roomFloor b k : ℝ) ≤ (k : ℝ)/P ∧
      (k : ℝ)/P < (roomFloor b k : ℝ) + 1 := by
  simp only [checkRoomFrequencies,Bool.and_eq_true,decide_eq_true_eq] at hc
  have H := of_decide_eq_true (List.all_eq_true.mp hc.2 k hk)
  let q := roomFloor b k
  change 0 < k ∧ q*b.num ≤ k*b.den ∧ k*a.den ≤ (q+1)*a.num at H
  obtain ⟨ha,hb,_⟩ := validInterval_sound hc.1.1
  have hx : 0 < (a.den : ℝ) := by exact_mod_cast ha
  have hy : 0 < (b.den : ℝ) := by exact_mod_cast hb
  have hap : 0 < endpoint a := div_pos (by exact_mod_cast hc.1.2) hx
  have hp : 0 < P := hap.trans hP.1
  have hlo : (q : ℝ)*endpoint b ≤ k := by
    rw [endpoint,←mul_div_assoc,div_le_iff₀ hy]
    exact_mod_cast H.2.1
  have hhi : (k : ℝ) ≤ ((q : ℝ)+1)*endpoint a := by
    rw [endpoint,←mul_div_assoc,le_div_iff₀ hx]
    exact_mod_cast H.2.2
  refine ⟨hp,H.1,(le_div_iff₀ hp).mpr ?_,(div_lt_iff₀ hp).mpr ?_⟩
  · exact (mul_le_mul_of_nonneg_left hP.2.le (by positivity)).trans hlo
  · exact hhi.trans_lt (mul_lt_mul_of_pos_left hP.1 (by positivity))

theorem room_floor_strict {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {P : ℝ} (hP : P ∈ Set.Ioo (endpoint a) (endpoint b)) {k : ℕ} (hk : k ∈ roomFrequencies) :
    (roomFloor b k : ℝ) < (k : ℝ)/P := by
  let Q := (P+endpoint b)/2
  have hPQ : P < Q := by dsimp [Q]; linarith [hP.2]
  have hQ : Q ∈ Set.Ioo (endpoint a) (endpoint b) :=
    ⟨hP.1.trans hPQ,by dsimp [Q]; linarith [hP.2]⟩
  obtain ⟨hp,hk0,_,_⟩ := room_floor_data hc hP hk
  exact (room_floor_data hc hQ hk).2.2.1.trans_lt
    (div_lt_div_of_pos_left (by exact_mod_cast hk0) hp hPQ)

theorem room_floor_eq {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {P : ℝ} (hP : P ∈ Set.Ioo (endpoint a) (endpoint b)) {k : ℕ} (hk : k ∈ roomFrequencies) :
    ⌊(k : ℝ)/P⌋ = (roomFloor b k : ℤ) := by
  obtain ⟨_,_,h₁,h₂⟩ := room_floor_data hc hP hk
  exact Int.floor_eq_iff.mpr (by simpa only [Int.cast_natCast] using And.intro h₁ h₂)

theorem room_wall_order {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {P : ℝ} (hP : P ∈ Set.Ioo (endpoint a) (endpoint b))
    {e f : ℤ} (he : e ∈ signedRoomWalls) (hf : f ∈ signedRoomWalls) (hef : e < f)
    (i j : ℤ) :
    (e : ℝ)+i*P < (f : ℝ)+j*P ↔ i-j ≤ (roomFloor b (f-e).toNat : ℤ) := by
  let k := (f-e).toNat
  have hk : k ∈ roomFrequencies := roomFrequency_of_walls he hf hef
  have hp := (room_floor_data hc hP hk).1
  have hcast : (k : ℝ) = (f : ℝ)-e := by
    have hz : (k : ℤ) = f-e := Int.toNat_of_nonneg (by omega)
    exact_mod_cast hz
  have hm : (e : ℝ)+i*P < (f : ℝ)+j*P ↔ ((i-j : ℤ) : ℝ) < (k : ℝ)/P := by
    rw [lt_div_iff₀ hp,hcast,Int.cast_sub,sub_mul]
    constructor <;> intro h <;> linarith
  rw [hm]
  constructor
  · intro h
    rw [← room_floor_eq hc hP hk]
    exact Int.le_floor.mpr h.le
  · intro h
    exact (show ((i-j : ℤ) : ℝ) ≤ (roomFloor b k : ℝ) by exact_mod_cast h).trans_lt
      (room_floor_strict hc hP hk)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem shortRoomFrequencies_checked :
    shortRows.all (fun r => checkRoomFrequencies r.a r.b) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem highRoomFrequencies_checked :
    highRows.all (fun r => checkRoomFrequencies r.a r.b) = true := by
  decide +kernel

end OddZetaFour.G46.Arithmetic
