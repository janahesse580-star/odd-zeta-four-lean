import OddZetaFour.G46.Arithmetic.PoleAliasCounts
import OddZetaFour.G46.Arithmetic.Normalization
import OddZetaFour.G46.Certificate.FastMiddle
import Batteries.Tactic.OpenPrivate

/-! The frozen compressed pole and zero arrays are exactly the arrays of
the concrete G46 kernel, away from the displayed lattice endpoints. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate Finset

def certificatePoleHits (x : ℤ) (p n : ℕ) : ℤ :=
  radii.foldl (fun s (r,m) => s+m*hits (-r*n) (r*n) x p) 0

theorem poleAliasMultiplicity_eq_certificate_off_walls (n p : ℕ) (hp : 0 < p) (x : ℤ)
    (hw : ∀ b : Fin 10, ¬ (-(Padic.poleRadius n b : ℤ) ≡ x [ZMOD (p : ℤ)])) :
    poleAliasMultiplicity n p x = certificatePoleHits x p n := by
  rw [poleAliasMultiplicity_eq_halfOpen_off_walls n p hp x hw]
  unfold certificatePoleHits radii Padic.poleRadius
  simp [Fin.sum_univ_succ, offsets, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

theorem numeratorAliasCount_eq_certificate_off_walls (n p : ℕ) (hp : 0 < p) (t : ℤ)
    (hlo : ∀ b : Fin 5, ¬(p : ℤ) ∣ -zeroRadiusHigh b*n-(t+center n))
    (hhi : ∀ b : Fin 5, ¬(p : ℤ) ∣ -zeroRadiusLow b*n-(t+center n)) :
    (numeratorAliasCount n p t : ℤ) = countZeros (t+center n) p n := by
  rw [numeratorAliasCount_eq_hits n p hp t]
  calc
    _ = ∑ b : Fin 5,
        (hits (zeroRadiusLow b*n) (zeroRadiusHigh b*n) (t+center n) p +
         hits (-zeroRadiusHigh b*n) (-zeroRadiusLow b*n) (t+center n) p) := by
      apply sum_congr rfl
      intro b _
      rw [hits_shift_back_eq_off_endpoints _ _ _ _ (by exact_mod_cast hp) (hlo b) (hhi b)]
    _ = _ := by
      unfold countZeros zeroBands zeroRadiusHigh zeroRadiusLow
      simp [Fin.sum_univ_succ,zeroStart,zeroEnd,Matrix.cons_val_zero,Matrix.cons_val_succ]
      ring

end OddZetaFour.G46.Arithmetic

namespace OddZetaFour.G46.Arithmetic

open private baseScore radii zeros from OddZetaFour.G46.Certificate.FastMiddle

theorem normalization_eq_middleBaseScore (n p : ℕ) [Fact p.Prime] (hp : 2 < p)
    (hlarge : 46*n < p^2) :
    padicValRat p (normalization n) = baseScore p n := by
  rw [normalization_first_layer n p hp hlarge]
  unfold baseScore
  norm_num [radii, zeros, Fin.sum_univ_succ, offsets, Padic.zone_zeroLengths, Matrix.cons_val_zero, Matrix.cons_val_succ]
  ring

end OddZetaFour.G46.Arithmetic

