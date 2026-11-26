import OddZetaFour.G46.Certificate.FastMiddle

namespace OddZetaFour.G46.Certificate

/-- The unsimplified local jet score, before its running maximum. -/
def middleJetAtom (m a e nd nz v0 : Int) (active : Bool) : Int :=
  let reserve := m - a - e
  let extra := if nd > 0 then reserve else min reserve nz
  a - v0 + extra + if active then e + 4 else 0

theorem middleJetAtom_le (m a e nd nz v0 : Int) (active : Bool)
    (he : 0 ≤ e) :
    middleJetAtom m a e nd nz v0 active ≤ m - v0 + 4 := by
  cases active <;> by_cases hnd : nd > 0 <;>
    simp [middleJetAtom, hnd, Int.min_def] <;> first | omega | (split <;> omega)

theorem middleJetAtom_first (m nd nz v0 : Int) (hnz : 0 ≤ nz) :
    middleJetAtom m (m - 1) 1 nd nz v0 true = m - v0 + 4 := by
  have hreserve : m - (m - 1) - 1 = 0 := by omega
  by_cases hnd : nd > 0 <;> simp [middleJetAtom, hreserve, hnd, hnz, Int.min_def] <;> omega

theorem middleOddAtomActive (p d t : Nat) (hp : 0 < p) (band : p ≤ 25 * d) :
    0 < (31 * d + t) / p := by
  have h : 1 ≤ (31 * d + t) / p := (Nat.le_div_iff_mul_le hp).2 (by omega)
  exact h

/-- For an interior folded residue, both floor counts are determined by
the Euclidean quotient and one signed jump at the folded wall. -/
theorem middleEndpointTwoFloors (p x t : Int) (hp : 0 < p)
    (ht : 0 < t) (hhalf : 2 * t < p) (hwall : t ≠ min (x % p) (p - x % p)) :
    (x - t) / p + (x + t) / p =
      2 * (x / p) +
        (if min (x % p) (p - x % p) < t then
          if x % p < p - x % p then -1 else if p - x % p < x % p then 1 else 0
        else 0) := by
  let r := x % p
  let q := x / p
  change t ≠ min r (p - r) at hwall
  change (x - t) / p + (x + t) / p =
    2 * q + (if min r (p - r) < t then
      if r < p - r then -1 else if p - r < r then 1 else 0 else 0)
  have hr₀ : 0 ≤ r := Int.emod_nonneg x (by omega)
  have hr₁ : r < p := Int.emod_lt_of_pos x hp
  have hx : r + q * p = x := Int.emod_add_ediv_mul x p
  have hminus : x - t = (r - t) + q * p := by omega
  have hplus : x + t = (r + t) + q * p := by omega
  have floorLeft : (r - t) / p = if r < t then -1 else 0 := by
    by_cases h : r < t
    · simp only [h, ↓reduceIte]
      have low : (-1 : Int) ≤ (r - t) / p := (Int.le_ediv_iff_mul_le hp).2 (by omega)
      have high : (r - t) / p < 0 := (Int.ediv_lt_iff_lt_mul hp).2 (by omega)
      omega
    · simp only [h, ↓reduceIte]
      have low : (0 : Int) ≤ (r - t) / p := (Int.le_ediv_iff_mul_le hp).2 (by omega)
      have high : (r - t) / p < 1 := (Int.ediv_lt_iff_lt_mul hp).2 (by omega)
      omega
  have floorRight : (r + t) / p = if p - r ≤ t then 1 else 0 := by
    by_cases h : p - r ≤ t
    · simp only [h, ↓reduceIte]
      have low : (1 : Int) ≤ (r + t) / p := (Int.le_ediv_iff_mul_le hp).2 (by omega)
      have high : (r + t) / p < 2 := (Int.ediv_lt_iff_lt_mul hp).2 (by omega)
      omega
    · simp only [h, ↓reduceIte]
      have low : (0 : Int) ≤ (r + t) / p := (Int.le_ediv_iff_mul_le hp).2 (by omega)
      have high : (r + t) / p < 1 := (Int.ediv_lt_iff_lt_mul hp).2 (by omega)
      omega
  rw [hminus, hplus, Int.add_mul_ediv_right _ _ (by omega), Int.add_mul_ediv_right _ _ (by omega),
      floorLeft, floorRight]
  by_cases low : r < p - r
  · have nmirror : ¬p - r ≤ t := by omega
    have minWall : min r (p - r) = r := by simp [Int.min_def, show r ≤ p - r by omega]
    by_cases jump : r < t <;> simp [low, nmirror, minWall, jump] <;> omega
  · by_cases high : p - r < r
    · have nlocal : ¬r < t := by omega
      have minWall : min r (p - r) = p - r := by simp [Int.min_def, show ¬r ≤ p - r by omega]
      have distinct : t ≠ p - r := minWall ▸ hwall
      by_cases jump : p - r < t
      · simp [high, low, nlocal, minWall, jump, show p - r ≤ t by omega] <;> omega
      · simp [nlocal, minWall, jump, show ¬p - r ≤ t by omega] <;> omega
    · have nlocal : ¬r < t := by omega
      have nmirror : ¬p - r ≤ t := by omega
      have minWall : min r (p - r) = r := by simp [Int.min_def, show r ≤ p - r by omega]
      simp [nlocal, nmirror, minWall] <;> omega

end OddZetaFour.G46.Certificate


