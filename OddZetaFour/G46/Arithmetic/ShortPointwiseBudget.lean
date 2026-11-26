import OddZetaFour.G46.Arithmetic.ShortPenaltyConcrete
import OddZetaFour.G46.Arithmetic.ShortRowLayers

/-! The true signed prime expense lies below the frozen integer numerator
at the same frequency, up to a fixed wall charge. -/

noncomputable section

open Finset

namespace OddZetaFour.G46.Arithmetic

open Certificate

theorem shortActualPenalty_strip_le (n p : ℕ) [Fact p.Prime] (hp : 0 < p)
    (hp2 : 2 < p) (hp25 : 25*n < p) (hp46 : p ≤ 46*n) (hsq : 46*n < p^2)
    (hodd : Odd p) (q : ℕ) (cutoff : ℤ) (split : Bool)
    (h31 : split = true → 31*n < p) (v : ℤ×ℤ)
    (hv : v ∈ shortGridStrips (4*p) (4*n))
    (r : Fin (p/2+1)) (hr : r ∈ shortGridInterior p v) :
    shortActualPenalty n p hp r q cutoff split ≤
      shortPenalty ((v.1+v.2)/2) (4*p) (4*n) q cutoff split := by
  obtain ⟨a,b⟩ := v
  have hs := (mem_filter.mp hr).2
  have hInt := shortGridStrip_interior_data p n a b (by exact_mod_cast hp) hv
  have hoff : r ∉ shortGridWallClasses p n := by
    intro h
    exact hInt.2.2 (4*(r.val:ℤ)) (mem_filter.mp h).2 hs
  calc
    _ ≤ shortPenalty r.val p n q cutoff split :=
      shortActualPenalty_le_certificate_of_off_walls n p hp hp2 hp25 hp46 hsq hodd r hoff
        q cutoff split h31
    _ = shortPenalty (4*(r.val:ℤ)) (4*p) (4*n) q cutoff split :=
      (shortPenalty_scale_four _ _ _ (by exact_mod_cast hp) _ _ _).symm
    _ = _ := shortPenalty_strip_constant p n (by exact_mod_cast hp) (by positivity)
      hv hs ⟨hInt.1,hInt.2.1⟩ q cutoff split

theorem signedPrimeExponent_le_shortNumeratorAt (n p : ℕ) [Fact p.Prime]
    (hn : 0 < n) (hp25 : 25*n < p) (hp46 : p ≤ 46*n) (hsq : 140*n < p^2)
    (row : Certificate.ShortRow) (h31 : (31*row.a.den ≤ row.a.num) → 31*n < p)
    (hB : 0 ≤ (shortNumeratorAt row (4*p) (4*n) : ℚ)/4 +
      17*(shortWallPenalty row.q row.cutoff : ℚ)) :
    signedPrimeExponent n p ≤
      ((shortNumeratorAt row (4*p) (4*n) : ℚ)/4 +
        17*(shortWallPenalty row.q row.cutoff : ℚ) : ℚ) := by
  have hp : 0 < p := by omega
  have hp2 : 2 < p := by omega
  have hsq' : 54*n < p^2 := by omega
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  let split : Bool := decide (31*row.a.den ≤ row.a.num)
  have hsplit : split = true → 31*n < p := fun h => h31 (of_decide_eq_true h)
  let M := shortWallPenalty row.q row.cutoff
  let f (r : Fin (p/2+1)) := shortActualPenalty n p hp r row.q row.cutoff split
  let A := (shortGridStrips (4*p) (4*n)).foldl (fun s v =>
    s+(v.2-v.1)*shortPenalty ((v.1+v.2)/2) (4*p) (4*n) row.q row.cutoff split) 0
  have hLat : 4*(∑ r, f r) ≤ A+68*M :=
    shortGrid_upper_penalty p n hp f row.q row.cutoff split M
      (shortWallPenalty_nonneg _ _)
      (fun r _ => shortActualPenalty_le_wallPenalty n p hp hp2 hp25 (by omega) hodd r _ _ _)
      (fun v hv r hr => shortActualPenalty_strip_le n p hp hp2 hp25 hp46 (by omega)
        hodd _ _ _ hsplit v hv r hr)
  have hLatQ : 4*((∑ r, f r : ℤ) : ℚ) ≤ (A : ℚ)+68*(M : ℚ) := by exact_mod_cast hLat
  have hBasis : foldedBasisCharge n p row.q ≤ (shortBasisAt p n row.q : ℚ) :=
    twoEvenRowPenalty_le_shortBasis n p row.q hp
  have hscale := shortBasisAt_scale (p:ℤ) n 4 (by decide) row.q
  have hnumZ : shortNumeratorAt row (4*p) (4*n) =
      4*shortBasisAt p n row.q-4*(fourRank n : ℤ)*row.cutoff+A := by
    rw [shortNumeratorAt_eq_basis_penalty,hscale]
    change 4*shortBasisAt p n row.q-70*(4*(n:ℤ))*row.cutoff+A = _
    unfold fourRank
    push_cast
    ring
  have hnum : (shortNumeratorAt row (4*p) (4*n) : ℚ) =
      4*(shortBasisAt p n row.q : ℚ)-4*(fourRank n : ℚ)*row.cutoff+(A:ℚ) := by
    exact_mod_cast hnumZ
  let D₁ := shortPlainScheme n p hp
  let D₂ := fun r => shortAlternativeScheme n p hp r split
  have hCast : (∑ r, min ((D₁ r).penalty row.q row.cutoff)
      ((D₂ r).penalty row.q row.cutoff)) = ((∑ r, f r : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    exact sum_congr rfl (fun r _ => (shortActualPenalty_cast n p hp r _ _ _).symm)
  have hGauss := Hpoly_gauss_of_min_foldedBlock_penalties n p row.q hp hp2 hsq.le
    row.cutoff D₁ D₂ (fun r => shortPlainScheme_valid n p hp (by omega) hsq' hodd r)
    (fun r => shortAlternativeScheme_valid n p hp (by omega) hsq' hodd r _)
  rw [hCast] at hGauss
  apply signedPrimeExponent_le_of_Hpoly_gauss n p _ hB
  apply gaussAtLeast_mono hGauss
  change -((shortNumeratorAt row (4*p) (4*n):ℚ)/4+17*(M:ℚ)) ≤ _
  linarith only [hLatQ,hBasis,hnum]

end OddZetaFour.G46.Arithmetic
