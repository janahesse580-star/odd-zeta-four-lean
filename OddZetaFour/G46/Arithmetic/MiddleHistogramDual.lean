import OddZetaFour.G46.Arithmetic.MiddleBandRate
import Batteries.Tactic.OpenPrivate

/-! A dual support identity for the actual integer histogram checked in
the ordinary middle band. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate

open private insertBin bump addStrip sweep maxCost sweepStart baseScore Wall
  SweepStart.poles SweepStart.roots SweepStart.walls
  from OddZetaFour.G46.Certificate.FastMiddle

private abbrev Descending (B : List (ℕ × ℕ)) : Prop :=
  B.Pairwise (fun x y => y.1 ≤ x.1)

/-- The first value at which the descending list fills the capacity. -/
def middleHistogramCutoff (capacity : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (v,c)::B => if capacity ≤ c then v else middleHistogramCutoff (capacity-c) B

/-- Sum of the individual excess costs at a fixed dual cutoff. -/
def middleHistogramExcess (cutoff : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (v,c)::B => c*(v-cutoff)+middleHistogramExcess cutoff B

private theorem middleHistogramCutoff_le (B : List (ℕ × ℕ)) (capacity v : ℕ)
    (h : ∀ x ∈ B, x.1 ≤ v) : middleHistogramCutoff capacity B ≤ v := by
  induction B generalizing capacity with
  | nil => simp [middleHistogramCutoff]
  | cons x B ih =>
    rcases x with ⟨u,c⟩
    rw [middleHistogramCutoff]
    split_ifs
    · exact h _ (List.mem_cons_self)
    · exact ih _ fun x hx => h x (List.mem_cons_of_mem _ hx)

private theorem middleHistogramExcess_eq_zero (B : List (ℕ × ℕ)) (v : ℕ)
    (h : ∀ x ∈ B, x.1 ≤ v) : middleHistogramExcess v B = 0 := by
  induction B with
  | nil => rfl
  | cons x B ih =>
    rcases x with ⟨u,c⟩
    have h₁ : u ≤ v := h _ (List.mem_cons_self)
    have h₂ : ∀ x ∈ B, x.1 ≤ v := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp [middleHistogramExcess, Nat.sub_eq_zero_of_le h₁, ih h₂]

private theorem insertBin_bound (x c v : ℕ) (B : List (ℕ × ℕ))
    (hx : x ≤ v) (h : ∀ y ∈ B, y.1 ≤ v) :
    ∀ y ∈ insertBin x c B, y.1 ≤ v := by
  induction B with
  | nil =>
    intro y hy
    have he : y = (x,c) := by simpa [insertBin] using hy
    rwa [he]
  | cons y B ih =>
    rcases y with ⟨u,d⟩
    have hu : u ≤ v := h _ (List.mem_cons_self)
    have hb : ∀ y ∈ B, y.1 ≤ v := fun y hy => h y (List.mem_cons_of_mem _ hy)
    intro y hy
    rw [insertBin] at hy
    split_ifs at hy with htt hte
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact h _ hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hu
      · exact hb _ hy
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact hu
      · exact ih hb _ hy

private theorem insertBin_descending (x c : ℕ) (B : List (ℕ × ℕ))
    (h : Descending B) : Descending (insertBin x c B) := by
  induction B with
  | nil => simp [insertBin, Descending]
  | cons y B ih =>
    rcases y with ⟨u,d⟩
    obtain ⟨hb,hs⟩ := List.pairwise_cons.mp h
    rw [insertBin]
    split_ifs with hlt heq
    · apply List.pairwise_cons.mpr
      refine ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hlt.le
      · exact (hb _ hz).trans hlt.le
    · exact List.pairwise_cons.mpr ⟨hb,hs⟩
    · exact List.pairwise_cons.mpr ⟨insertBin_bound x c u B (by omega) hb, ih hs⟩

private theorem bump_descending (x c : ℕ) (B : List (ℕ × ℕ))
    (h : Descending B) : Descending (bump B x c) := by
  unfold bump
  split
  · exact h
  · exact insertBin_descending x c B h

private theorem addStrip_descending (q : Option ℕ) (B : List (ℕ × ℕ)) (w m c : ℕ)
    (h : Descending B) : Descending (addStrip q B w m c) := by
  unfold addStrip
  split
  · exact h
  · cases q with
    | none => exact bump_descending _ _ _ h
    | some q =>
      dsimp only
      have hloop (xs : List ℕ) (A : List (ℕ × ℕ)) (hA : Descending A) :
          Descending (xs.foldl (fun acc i => bump acc (c-2*(i+1)) w) A) := by
        induction xs generalizing A with
        | nil => exact hA
        | cons x xs ih =>
          rw [List.foldl_cons]
          exact ih _ (bump_descending _ _ _ hA)
      exact hloop _ _ (bump_descending _ _ _ h)

private theorem sweep_descending (q : Option ℕ) (poles cost : ℤ)
    (B : List (ℕ × ℕ)) (walls : List Wall) (h : Descending B) :
    Descending (sweep q poles cost B walls) := by
  induction walls generalizing poles cost B with
  | nil => simpa [sweep] using h
  | cons l tail ih =>
    cases tail with
    | nil => simpa [sweep] using h
    | cons r tail =>
      rw [sweep]
      exact ih _ _ _ (addStrip_descending _ _ _ _ _ h)

/-- The greedy cap equals the exact signed-dual expression at its cutoff. -/
theorem maxCost_eq_middleHistogramDual (capacity : ℕ) (B : List (ℕ × ℕ))
    (h : Descending B) :
    maxCost capacity B =
      capacity*middleHistogramCutoff capacity B +
        middleHistogramExcess (middleHistogramCutoff capacity B) B := by
  induction B generalizing capacity with
  | nil => simp [maxCost, middleHistogramCutoff, middleHistogramExcess]
  | cons x B ih =>
    rcases x with ⟨v,c⟩
    obtain ⟨hv,hs⟩ := List.pairwise_cons.mp h
    by_cases hc : capacity ≤ c
    · rw [maxCost, min_eq_left hc, ite_eq_left rfl, middleHistogramCutoff, ite_eq_left hc]
      simp [middleHistogramExcess, middleHistogramExcess_eq_zero B v hv]
    · have hcl : c < capacity := lt_of_not_ge hc
      have hcne : c ≠ capacity := hcl.ne
      rw [maxCost, min_eq_right hcl.le, ite_eq_right hcne, middleHistogramCutoff, ite_eq_right hc]
      rw [ih _ hs]
      let u := middleHistogramCutoff (capacity-c) B
      have hu : u ≤ v := middleHistogramCutoff_le B _ v hv
      have hvu : u+(v-u) = v := Nat.add_sub_of_le hu
      have hcu : c+(capacity-c) = capacity := Nat.add_sub_of_le hcl.le
      change c*v+((capacity-c)*u+middleHistogramExcess u B) =
        capacity*u+(c*(v-u)+middleHistogramExcess u B)
      calc
        _ = c*(u+(v-u))+((capacity-c)*u+middleHistogramExcess u B) := by rw [hvu]
        _ = (c+(capacity-c))*u+(c*(v-u)+middleHistogramExcess u B) := by ring
        _ = _ := by rw [hcu]

/-- The same sorted bins as the frozen checker, without recomputing its
greedy rank cap. -/
def middleSweepBins (p d : ℕ) (q : Option ℕ) : List (ℕ × ℕ) :=
  let start := sweepStart p d
  let cost := 4 + SweepStart.poles start - SweepStart.roots start - baseScore p d
  sweep q (SweepStart.poles start) cost [] (SweepStart.walls start)

def middleFoldCharge (p d : ℕ) (q : Option ℕ) : ℕ :=
  match q with
  | none => 0
  | some q =>
    let h := 70*d
    let k := 2*h/p
    ((k-q)*(4*h-p*(k+q+1)))/2

set_option maxHeartbeats 1200000 in
theorem fastMiddleNumerator_eq_dual (p d : ℕ) (q : Option ℕ) :
    fastMiddleNumerator p d q =
      let B := middleSweepBins p d q
      let cutoff := middleHistogramCutoff (70*d) B
      middleFoldCharge p d q + ((70*d)*cutoff+middleHistogramExcess cutoff B) := by
  have he : fastMiddleNumerator p d q =
      middleFoldCharge p d q + maxCost (70*d) (middleSweepBins p d q) := by
    cases q <;> rfl
  rw [he]
  have hB : Descending (middleSweepBins p d q) := by
    unfold middleSweepBins
    exact sweep_descending _ _ _ _ _ List.Pairwise.nil
  exact congrArg (middleFoldCharge p d q + ·) (maxCost_eq_middleHistogramDual _ _ hB)

end OddZetaFour.G46.Arithmetic

