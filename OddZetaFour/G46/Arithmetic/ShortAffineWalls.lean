import OddZetaFour.G46.Arithmetic.RoomAffineOrder
import OddZetaFour.G46.Arithmetic.ShortGridRounding

/-! Symbolic walls on a short room. The integer evaluator uses exactly the
certificate's folded residues, and ordering transfers between room samples. -/

noncomputable section

namespace OddZetaFour.G46.Arithmetic

open Certificate

inductive RoomWall where
  | translated (intercept slope : ℤ)
  | half
  deriving DecidableEq

def RoomWall.Good : RoomWall → Prop
  | .translated e _ => e ∈ signedRoomWalls
  | .half => True

def RoomWall.value (P : ℝ) : RoomWall → ℝ
  | .translated e j => e+j*P
  | .half => P/2

def RoomWall.grid (p D : ℤ) : RoomWall → ℤ
  | .translated e j => e*D+j*p
  | .half => p/2

theorem roomWall_floor_ediv (k p : ℤ) (hp : 0 < p) :
    ⌊(k : ℝ)/(p : ℝ)⌋ = k/p := by
  simpa only [Int.floor_intCast] using
    (Int.floor_div_cast_of_nonneg (k := ℝ) hp.le (k : ℝ))

theorem roomWall_grid_normalized (p D : ℤ) (hD : 0 < D) (hp2 : 2 ∣ p)
    (w : RoomWall) :
    ((w.grid p D : ℤ) : ℝ)/(D : ℝ) = w.value ((p : ℝ)/(D : ℝ)) := by
  have hd : (D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hD.ne'
  cases w with
  | translated e j =>
    simp only [RoomWall.grid, RoomWall.value, Int.cast_add, Int.cast_mul]
    field_simp
  | half =>
    obtain ⟨k,hk⟩ := hp2
    rw [hk]
    norm_num [RoomWall.grid,RoomWall.value,Int.mul_ediv_cancel_left]
    ring

theorem roomWall_value_lt_iff {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {P Q : ℝ} (hP : P ∈ Set.Ioo (endpoint a) (endpoint b))
    (hQ : Q ∈ Set.Ioo (endpoint a) (endpoint b))
    {x y : RoomWall} (hx : x.Good) (hy : y.Good) :
    x.value P < y.value P ↔ x.value Q < y.value Q := by
  cases x <;> cases y
  · exact room_translated_wall_order hc hP hQ hx hy _ _
  · exact (room_translated_wall_half_order hc hP hQ hx _).1
  · exact (room_translated_wall_half_order hc hP hQ hy _).2
  · simp

theorem roomWall_grid_lt_iff {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {p D p' D' : ℤ} (hD : 0 < D) (hD' : 0 < D') (he : 2 ∣ p) (he' : 2 ∣ p')
    (hP : (p : ℝ)/(D : ℝ) ∈ Set.Ioo (endpoint a) (endpoint b))
    (hQ : (p' : ℝ)/(D' : ℝ) ∈ Set.Ioo (endpoint a) (endpoint b))
    {x y : RoomWall} (hx : x.Good) (hy : y.Good) :
    x.grid p D < y.grid p D ↔ x.grid p' D' < y.grid p' D' := by
  have equiv (v d : ℤ) (hd : 0 < d) (hv : 2 ∣ v) :
      x.grid v d < y.grid v d ↔
        x.value ((v : ℝ)/(d : ℝ)) < y.value ((v : ℝ)/(d : ℝ)) := by
    rw [← roomWall_grid_normalized v d hd hv x,← roomWall_grid_normalized v d hd hv y,
      div_lt_div_iff_of_pos_right (by exact_mod_cast hd)]
    exact Int.cast_lt.symm
  exact (equiv p D hD he).trans ((roomWall_value_lt_iff hc hP hQ hx hy).trans
    (equiv p' D' hD' he').symm)

theorem roomWall_grid_eq_iff {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {p D p' D' : ℤ} (hD : 0 < D) (hD' : 0 < D') (he : 2 ∣ p) (he' : 2 ∣ p')
    (hP : (p : ℝ)/(D : ℝ) ∈ Set.Ioo (endpoint a) (endpoint b))
    (hQ : (p' : ℝ)/(D' : ℝ) ∈ Set.Ioo (endpoint a) (endpoint b))
    {x y : RoomWall} (hx : x.Good) (hy : y.Good) :
    x.grid p D = y.grid p D ↔ x.grid p' D' = y.grid p' D' := by
  have h₁ := roomWall_grid_lt_iff hc hD hD' he he' hP hQ hy hx
  have h₂ := roomWall_grid_lt_iff hc hD hD' he he' hP hQ hx hy
  omega

private theorem roomWall_zero_good : (RoomWall.translated 0 0).Good := by
  simp [RoomWall.Good,signedRoomWalls]

theorem roomWall_pos_floor {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {P : ℝ} (hP : P ∈ Set.Ioo (endpoint a) (endpoint b))
    {e : ℤ} (he : e ∈ signedRoomWalls) (he0 : 0 < e) :
    ⌊(e : ℝ)/P⌋ = (roomFloor b e.toNat : ℤ) ∧
       (roomFloor b e.toNat : ℝ) < (e : ℝ)/P := by
  have hmem : (0 : ℤ) ∈ signedRoomWalls := roomWall_zero_good
  have hk : e.toNat ∈ roomFrequencies := by
    simpa only [sub_zero] using roomFrequency_of_walls hmem he he0
  have he' : (e.toNat : ℝ) = e := by exact_mod_cast (Int.toNat_of_nonneg he0.le)
  rw [← he']
  exact ⟨room_floor_eq hc hP hk,room_floor_strict hc hP hk⟩

theorem roomWall_ediv_pair {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    {p D : ℤ} (hp : 0 < p) (hD : 0 < D)
    (hP : (p : ℝ)/(D : ℝ) ∈ Set.Ioo (endpoint a) (endpoint b))
    {e : ℤ} (he : e ∈ signedRoomWalls) (he0 : 0 < e) :
    e*D/p = roomFloor b e.toNat ∧ (-e*D)/p = -(roomFloor b e.toNat : ℤ)-1 := by
  let P : ℝ := (p : ℝ)/(D : ℝ)
  have hdiv : (((e*D : ℤ) : ℝ)/(p : ℝ))=(e : ℝ)/P := by
    unfold P
    push_cast
    rw [div_div_eq_mul_div]
  have hdiv' : (((-e*D : ℤ) : ℝ)/(p : ℝ))=-((e : ℝ)/P) := by
    rw [← hdiv]
    push_cast
    ring
  obtain ⟨hfloor,hstrict⟩ := roomWall_pos_floor hc hP he he0
  constructor
  · rw [← roomWall_floor_ediv _ _ hp,hdiv,hfloor]
  · rw [← roomWall_floor_ediv _ _ hp,hdiv']
    apply Int.floor_eq_iff.mpr
    have hi := Int.lt_floor_add_one ((e : ℝ)/P)
    rw [hfloor] at hi
    have hhi : (e : ℝ)/P < (roomFloor b e.toNat : ℝ)+1 := by
      simpa only [Int.cast_natCast] using hi
    have hlo : (roomFloor b e.toNat : ℝ) < (e : ℝ)/P := hstrict
    push_cast
    constructor <;> linarith only [hhi,hlo]

end OddZetaFour.G46.Arithmetic
