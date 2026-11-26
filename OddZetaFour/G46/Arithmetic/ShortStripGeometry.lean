import OddZetaFour.G46.Arithmetic.ShortStripLabels
import OddZetaFour.G46.Arithmetic.ShortStripConstancy

/-! Translated raw walls cannot pass through a common strip. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate

structure ShortRoomGrid (a b : Endpt) where
  p : ℤ
  D : ℤ
  hp : 0 < p
  hD : 0 < D
  p4 : 4 ∣ p
  D4 : 4 ∣ D
  freq : (p : ℝ)/(D : ℝ) ∈ Set.Ioo (endpoint a) (endpoint b)

namespace ShortRoomGrid

theorem p2 {a b : Endpt} (G : ShortRoomGrid a b) : 2 ∣ G.p :=
  dvd_trans (by decide : (2 : ℤ) ∣ 4) G.p4

def eval {a b : Endpt} (G : ShortRoomGrid a b) (x : RoomWall) := x.grid G.p G.D

def sample {a b : Endpt} (G : ShortRoomGrid a b) (x y : RoomWall) : ℤ :=
  (G.eval x+G.eval y)/2

theorem eval_lt_transfer {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    (G H : ShortRoomGrid a b) {x y : RoomWall} (hx : x.Good) (hy : y.Good) :
    G.eval x < G.eval y ↔ H.eval x < H.eval y :=
  roomWall_grid_lt_iff hc G.hD H.hD G.p2 H.p2 G.freq H.freq hx hy

private theorem short_strip_sample {a b : Endpt} (G : ShortRoomGrid a b) (l u : ℤ)
    (h : (l,u) ∈ shortGridStrips G.p G.D) :
    l < (l+u)/2 ∧ (l+u)/2 < u ∧
      ∀ z ∈ shortGridWalls G.p G.D, ¬(l<z ∧ z<u) := by
  obtain ⟨p,hp⟩ := G.p4
  obtain ⟨D,hD⟩ := G.D4
  have hpos := G.hp
  rw [hp] at hpos h ⊢
  rw [hD] at h ⊢
  exact shortGridStrip_interior_data p D l u (by omega) h

private theorem short_strip_range {a b : Endpt} (G : ShortRoomGrid a b) (l u : ℤ)
    (h : (l,u) ∈ shortGridStrips G.p G.D) :
    0 ≤ l ∧ l < u ∧ u ≤ G.p/2 := by
  obtain ⟨p,hp⟩ := G.p4
  obtain ⟨D,hD⟩ := G.D4
  have hpos := G.hp
  rw [hp] at hpos h ⊢
  rw [hD] at h
  obtain ⟨hl,hu,hp',_⟩ := shortGridStrip_window p D l u (by omega) h
  exact ⟨hl,hu,by omega⟩

theorem sample_nonneg {a b : Endpt} (G : ShortRoomGrid a b) (x y : RoomWall)
    (h : (G.eval x,G.eval y) ∈ shortGridStrips G.p G.D) : 0 ≤ G.sample x y := by
  have h₀ := (short_strip_range G _ _ h).1
  exact h₀.trans (short_strip_sample G _ _ h).1.le

private theorem not_between_raw {a b : Endpt} (G : ShortRoomGrid a b)
    (x y : RoomWall) (hxy : (G.eval x,G.eval y) ∈ shortGridStrips G.p G.D)
    (w : RoomWall) (hw : w.Good) :
    ¬ (G.eval x < G.eval w ∧ G.eval w < G.eval y) := by
  obtain ⟨hl,_,hu⟩ := short_strip_range G _ _ hxy
  have hmid := (short_strip_sample G _ _ hxy).2.2
  cases w with
  | half =>
    intro h
    exact (not_lt_of_ge hu) h.2
  | translated e j =>
    intro h
    have h₀ : 0 ≤ e*G.D+j*G.p := hl.trans h.1.le
    have h₁ : e*G.D+j*G.p ≤ G.p/2 := h.2.le.trans hu
    have hm := short_wall_of_shift G.p G.D _ e j G.hp h₀ (by omega) hw rfl
    exact hmid _ hm h

theorem sample_lt_transfer {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    (G H : ShortRoomGrid a b) (x y w : RoomWall)
    (hx : x.Good) (hy : y.Good) (hw : w.Good)
    (hG : (G.eval x,G.eval y) ∈ shortGridStrips G.p G.D)
    (hH : (H.eval x,H.eval y) ∈ shortGridStrips H.p H.D) :
    (G.sample x y < G.eval w ↔ H.sample x y < H.eval w) ∧
    (G.eval w < G.sample x y ↔ H.eval w < H.sample x y) := by
  have left (J : ShortRoomGrid a b) (hJ : (J.eval x,J.eval y) ∈ shortGridStrips J.p J.D) :
      J.sample x y < J.eval w ↔ J.eval x < J.eval w := by
    have h := short_strip_sample J _ _ hJ
    have hbad := not_between_raw J x y hJ w hw
    constructor
    · exact fun ht => h.1.trans ht
    · intro ht
      have hh : J.eval y ≤ J.eval w := le_of_not_gt (fun hy => hbad ⟨ht,hy⟩)
      exact h.2.1.trans_le hh
  have right (J : ShortRoomGrid a b) (hJ : (J.eval x,J.eval y) ∈ shortGridStrips J.p J.D) :
      J.eval w < J.sample x y ↔ J.eval w < J.eval y := by
    have h := short_strip_sample J _ _ hJ
    have hbad := not_between_raw J x y hJ w hw
    constructor
    · exact fun ht => ht.trans h.2.1
    · intro ht
      have hh : J.eval w ≤ J.eval x := le_of_not_gt (fun hx => hbad ⟨hx,ht⟩)
      exact hh.trans_lt h.1
  exact ⟨(left G hG).trans ((eval_lt_transfer hc G H hx hw).trans (left H hH).symm),
    (right G hG).trans ((eval_lt_transfer hc G H hw hy).trans (right H hH).symm)⟩

theorem sample_ediv_eq {a b : Endpt} (hc : checkRoomFrequencies a b = true)
    (G H : ShortRoomGrid a b) (x y : RoomWall) (hx : x.Good) (hy : y.Good)
    (hG : (G.eval x,G.eval y) ∈ shortGridStrips G.p G.D)
    (hH : (H.eval x,H.eval y) ∈ shortGridStrips H.p H.D)
    (e : ℤ) (he : e ∈ signedRoomWalls) :
    (e*G.D-G.sample x y)/G.p = (e*H.D-H.sample x y)/H.p := by
  let j := (e*G.D-G.sample x y)/G.p
  have hj : (e*G.D-G.sample x y)/G.p = j := rfl
  obtain ⟨hG₁,hG₂⟩ := (Int.ediv_eq_iff_of_pos G.hp).mp hj
  have hG₁' : G.sample x y ≤ G.eval (.translated e (-j)) := by
    change _ ≤ e*G.D+(-j)*G.p
    rw [neg_mul]
    linarith
  have hG₂' : G.eval (.translated e (-(j+1))) < G.sample x y := by
    change e*G.D+(-(j+1))*G.p < _
    rw [neg_mul,add_mul,one_mul]
    linarith
  have h₁ := (sample_lt_transfer hc G H x y (.translated e (-j)) hx hy he hG hH).2
  have h₂ := (sample_lt_transfer hc G H x y (.translated e (-(j+1))) hx hy he hG hH).2
  have hH₁ : H.sample x y ≤ H.eval (.translated e (-j)) :=
    le_of_not_gt (mt h₁.mpr (not_lt_of_ge hG₁'))
  have hH₂ := h₂.mp hG₂'
  rw [hj]
  symm
  apply (Int.ediv_eq_iff_of_pos H.hp).mpr
  change _ ≤ e*H.D+(-j)*H.p at hH₁
  change e*H.D+(-(j+1))*H.p < _ at hH₂
  rw [neg_mul] at hH₁
  rw [neg_mul,add_mul,one_mul] at hH₂
  constructor <;> linarith

end ShortRoomGrid
end OddZetaFour.G46.Arithmetic
