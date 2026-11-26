import OddZetaFour.G46.Arithmetic.ShortGridRounding
import OddZetaFour.G46.Arithmetic.RoomWallOrder

/-! Every integer input used by the short-window penalty is constant
between successive folded walls.  The fourfold dilation leaves the
penalty at a scaled lattice radius unchanged. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate

private theorem short_foldl_congr {α β : Type*} {xs : List α} {f g : β → α → β}
    (h : ∀ s x, x ∈ xs → f s x = g s x) (s : β) :
    xs.foldl f s = xs.foldl g s := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.foldl_cons,h s a List.mem_cons_self]
    exact ih (fun u x hx => h u x (List.mem_cons_of_mem _ hx)) _

private theorem short_min_emod_of_modeq (p z u : ℤ) (hp : 0 < p)
    (h0 : 0 ≤ z) (h2 : 2*z ≤ p) (h : u ≡ z [ZMOD p]) :
    min (u%p) ((-u)%p) = z := by
  have hz : z < p := by omega
  have he : u%p = z := (show u%p = z%p from h).trans (Int.emod_eq_of_lt h0 hz)
  rw [Int.neg_emod, Int.natAbs_of_nonneg hp.le, he]
  split_ifs <;> omega

theorem short_wall_of_shift (p D z e j : ℤ) (hp : 0 < p)
    (h0 : 0 ≤ z) (h2 : 2*z ≤ p) (he : e ∈ signedRoomWalls) (hz : z = e*D+j*p) :
    z ∈ shortGridWalls p D := by
  have h : e*D ≡ z [ZMOD p] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨j,?_⟩
    rw [hz]
    ring
  unfold signedRoomWalls at he
  simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_map] at he
  rcases he with rfl | ht | ⟨t,ht,rfl⟩
  · have hh : z%p = 0 := by
      change (0:ℤ)*D%p = z%p at h
      simpa using h.symm
    have hc : z%p = z := Int.emod_eq_of_lt h0 (by omega)
    rw [hc] at hh
    simp [shortGridWalls,hh]
  · have h' := short_min_emod_of_modeq p z (e*D) hp h0 h2 h
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    exact ⟨e,ht,by rwa [show -e*D = -(e*D) by ring]⟩
  · rw [neg_mul] at h
    have h' := short_min_emod_of_modeq p z (-(t*D)) hp h0 h2 h
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨t,ht,?_⟩
    rw [show -t*D = -(t*D) by ring, min_comm]
    simpa only [neg_neg] using h'

private theorem shortStrip_comparisons (p D : ℤ) (hp : 0 < p)
    {a b x y : ℤ} (hv : (a,b) ∈ shortGridStrips (4*p) (4*D))
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b)
    {e : ℤ} (he : e ∈ signedRoomWalls) (j : ℤ) :
    (x < e*(4*D)+j*(4*p) ↔ y < e*(4*D)+j*(4*p)) ∧
      (e*(4*D)+j*(4*p) < x ↔ e*(4*D)+j*(4*p) < y) := by
  let z := e*(4*D)+j*(4*p)
  have hw : ¬(a < z ∧ z < b) := by
    intro h
    obtain ⟨ha,_,hb,_⟩ := shortGridStrip_window p D a b hp hv
    have hmem := short_wall_of_shift (4*p) (4*D) z e j (by omega)
      (by omega) (by omega) he rfl
    exact (shortGridStrip_interior_data p D a b hp hv).2.2 z hmem h
  change (x<z ↔ y<z) ∧ (z<x ↔ z<y)
  omega

private theorem shortStrip_ediv (p D : ℤ) (hp : 0 < p)
    {a b x y : ℤ} (hv : (a,b) ∈ shortGridStrips (4*p) (4*D))
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b)
    {e : ℤ} (he : e ∈ signedRoomWalls) :
    (e*(4*D)-x)/(4*p) = (e*(4*D)-y)/(4*p) := by
  have h (j : ℤ) : ((e*(4*D)-x)/(4*p) < j) ↔ ((e*(4*D)-y)/(4*p) < j) := by
    rw [Int.ediv_lt_iff_lt_mul (by omega : 0 < 4*p),
      Int.ediv_lt_iff_lt_mul (by omega : 0 < 4*p)]
    have hf : e*(4*D)+(-j)*(4*p)=e*(4*D)-j*(4*p) := by ring
    have hxy := (shortStrip_comparisons p D hp hv hx hy he (-j)).2
    rw [hf] at hxy
    constructor <;> intro h₁
    · apply (sub_lt_iff_lt_add').mpr
      have h₂ := hxy.mp (by linarith only [h₁])
      linarith only [h₂]
    · apply (sub_lt_iff_lt_add').mpr
      have h₂ := hxy.mpr (by linarith only [h₁])
      linarith only [h₂]
  have h₁ := h ((e*(4*D)-x)/(4*p))
  have h₂ := h ((e*(4*D)-y)/(4*p))
  omega

private theorem short_endpoints_signed (e : ℤ) (h : e ∈ endpoints) :
    e ∈ signedRoomWalls ∧ -e ∈ signedRoomWalls := by
  unfold signedRoomWalls
  constructor
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨e,h,rfl⟩))

private theorem short_radii_endpoints (v : ℤ×ℤ) (h : v ∈ radii) : v.1 ∈ endpoints := by
  have hcheck : radii.all (fun w => decide (w.1 ∈ endpoints)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hcheck v h)

private theorem short_zeroBands_endpoints (v : ℤ×ℤ) (h : v ∈ zeroBands) :
    v.1 ∈ endpoints ∧ v.2 ∈ endpoints := by
  have hcheck : zeroBands.all (fun w => decide (w.1 ∈ endpoints ∧ w.2 ∈ endpoints)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hcheck v h)

private theorem short_multiplicity_congr (x y D : ℤ)
    (h : ∀ v ∈ radii, (x < v.1*D ↔ y < v.1*D)) :
    Certificate.multiplicity x D = Certificate.multiplicity y D := by
  unfold Certificate.multiplicity
  apply short_foldl_congr
  intro s v hv
  exact if_congr (h v hv) rfl rfl

private theorem short_evalZeros_congr (x y D : ℤ)
    (h : ∀ v ∈ zeroBands, (v.1*D < x ∧ x < v.2*D ↔ v.1*D < y ∧ y < v.2*D)) :
    evalZeros x D = evalZeros y D := by
  unfold evalZeros
  apply short_foldl_congr
  intro s v hv
  apply if_congr _ rfl rfl
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using h v hv

theorem shortPenalty_strip_constant (p D : ℤ) (hp : 0 < p) (hD : 0 ≤ D)
    {a b x y : ℤ} (hv : (a,b) ∈ shortGridStrips (4*p) (4*D))
    (hx : a < x ∧ x < b) (hy : a < y ∧ y < b)
    (q : ℕ) (cutoff : ℤ) (isolated : Bool) :
    shortPenalty x (4*p) (4*D) q cutoff isolated =
      shortPenalty y (4*p) (4*D) q cutoff isolated := by
  have hall (e : ℤ) (he : e ∈ endpoints) : e ∈ signedRoomWalls ∧ -e ∈ signedRoomWalls :=
    short_endpoints_signed e he
  have h1 : Certificate.multiplicity x (4*D) = Certificate.multiplicity y (4*D) := by
    apply short_multiplicity_congr
    intro v hh
    have H := (shortStrip_comparisons p D hp hv hx hy (hall _ (short_radii_endpoints v hh)).1 0).1
    simpa only [zero_mul,add_zero] using H
  have h2 : Certificate.multiplicity (4*p-x) (4*D) = Certificate.multiplicity (4*p-y) (4*D) := by
    apply short_multiplicity_congr
    intro v hh
    have H := (shortStrip_comparisons p D hp hv hx hy (hall _ (short_radii_endpoints v hh)).2 1).2
    constructor <;> intro h
    · have hy' := H.mp (by linarith only [h])
      linarith only [hy']
    · have hx' := H.mpr (by linarith only [h])
      linarith only [hx']
  have hz : countZeros x (4*p) (4*D) = countZeros y (4*p) (4*D) := by
    unfold countZeros
    apply short_foldl_congr
    intro s v hv'
    obtain ⟨hlo,hhi⟩ := short_zeroBands_endpoints v hv'
    obtain ⟨lo,hi⟩ := v
    dsimp only at hlo hhi ⊢
    unfold hits
    rw [shortStrip_ediv p D hp hv hx hy (hall _ hlo).2,
      shortStrip_ediv p D hp hv hx hy (hall _ hhi).2,
      shortStrip_ediv p D hp hv hx hy (hall _ hlo).1,
      shortStrip_ediv p D hp hv hx hy (hall _ hhi).1]
  have heval : evalZeros (4*p-x) (4*D) = evalZeros (4*p-y) (4*D) := by
    apply short_evalZeros_congr
    intro v hv'
    obtain ⟨hlo,hhi⟩ := short_zeroBands_endpoints v hv'
    have H₁ := (shortStrip_comparisons p D hp hv hx hy (hall _ hlo).2 1).1
    have H₂ := (shortStrip_comparisons p D hp hv hx hy (hall _ hhi).2 1).2
    constructor <;> intro h
    · have hh := H₁.mp (by linarith only [h.1])
      have hl := H₂.mp (by linarith only [h.2])
      constructor <;> linarith only [hh,hl]
    · have hh := H₁.mpr (by linarith only [h.1])
      have hl := H₂.mpr (by linarith only [h.2])
      constructor <;> linarith only [hh,hl]
  have hreg : ((31*(4*D)+x)/(4*p) == 0) = ((31*(4*D)+y)/(4*p) == 0) := by
    have ha := (shortGridStrip_window p D a b hp hv).1
    have H := (shortStrip_comparisons p D hp hv hx hy (hall 31 (by decide)).2 1).1
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,Int.ediv_eq_iff_of_pos (by omega : 0<4*p),zero_mul,zero_add,one_mul]
    constructor <;> intro h
    · have hh := H.mp (by linarith only [h.2])
      exact ⟨by omega,by linarith only [hh]⟩
    · have hh := H.mpr (by linarith only [h.2])
      exact ⟨by omega,by linarith only [hh]⟩
  unfold shortPenalty
  dsimp only
  rw [h1,h2,hz,heval,hreg]

theorem short_ediv_scale_four (p t : ℤ) (hp : 0 < p) :
    (4*t)/(4*p) = t/p := by
  exact Int.mul_ediv_mul_of_pos _ _ (by decide)

theorem shortPenalty_scale_four (x p D : ℤ) (hp : 0 < p) (q : ℕ)
    (cutoff : ℤ) (isolated : Bool) :
    shortPenalty (4*x) (4*p) (4*D) q cutoff isolated =
      shortPenalty x p D q cutoff isolated := by
  have hm (t : ℤ) : Certificate.multiplicity (4*t) (4*D) = Certificate.multiplicity t D := by
    unfold Certificate.multiplicity
    apply short_foldl_congr
    intro s v _
    apply if_congr _ rfl rfl
    constructor <;> intro h <;> linarith only [h]
  have hz : countZeros (4*x) (4*p) (4*D) = countZeros x p D := by
    unfold countZeros
    apply short_foldl_congr
    rintro s ⟨lo,hi⟩ _
    dsimp only
    unfold hits
    rw [show -lo*(4*D)-4*x = 4*(-lo*D-x) by ring,
      show -hi*(4*D)-4*x = 4*(-hi*D-x) by ring,
      show lo*(4*D)-4*x = 4*(lo*D-x) by ring,
      show hi*(4*D)-4*x = 4*(hi*D-x) by ring]
    simp only [short_ediv_scale_four p _ hp]
  have he (t : ℤ) : evalZeros (4*t) (4*D) = evalZeros t D := by
    unfold evalZeros
    apply short_foldl_congr
    intro s v _
    apply if_congr _ rfl rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]
  have hb :
      (radii.foldl (fun s (v,m) => s+m*(2*v*(4*D)/(4*p))) 0 -
        zeroBands.foldl (fun s (a,b) => s+2*((b-a)*(4*D)/(4*p))) 0) =
      (radii.foldl (fun s (v,m) => s+m*(2*v*D/p)) 0 -
        zeroBands.foldl (fun s (a,b) => s+2*((b-a)*D/p)) 0) := by
    congr 1
    · apply short_foldl_congr
      rintro s ⟨v,m⟩ _
      dsimp only
      rw [show 2*v*(4*D) = 4*(2*v*D) by ring, short_ediv_scale_four p _ hp]
    · apply short_foldl_congr
      rintro s ⟨a,b⟩ _
      dsimp only
      rw [show (b-a)*(4*D) = 4*((b-a)*D) by ring, short_ediv_scale_four p _ hp]
  unfold shortPenalty
  dsimp only
  rw [hb, hm, show 4*p-4*x = 4*(p-x) by ring, hm, hz, he,
    show 31*(4*D)+4*x = 4*(31*D+x) by ring, short_ediv_scale_four p _ hp]

end OddZetaFour.G46.Arithmetic
