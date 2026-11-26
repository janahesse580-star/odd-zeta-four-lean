import OddZetaSix.SixFunctional
import OddZetaSix.Statement

/-! ## Fixed G46 kernel and target values -/

noncomputable section
open Polynomial OddZetaSix
open scoped BigOperators

namespace OddZetaFour.G46

def fourRank (n : ℕ) : ℕ := 70 * n

def normalizer (n : ℕ) : ℝ := 3220 * (n : ℝ) ^ 2

def fourWeights : Finset ℕ := {7, 9, 11, 13}

def fourValues (s : Fin 4) : ℝ :=
  (riemannZeta ((7 + 2 * s.val : ℕ) : ℂ)).re

def offsets : Fin 10 → ℕ := ![0, 0, 0, 0, 2, 3, 4, 5, 6, 7]

def center (n : ℕ) : ℕ := 41 * n + 1

/-- Each left zero block consists of integers from `zeroStart b * n + 1`
through `zeroEnd b * n`. -/
def zeroStart : Fin 5 → ℤ := ![0, -1, -2, -3, -4]

def zeroEnd : Fin 5 → ℕ := ![10, 10, 10, 11, 12]

def zeroLength (b : Fin 5) : ℕ := ((zeroEnd b : ℤ) - zeroStart b).toNat

def leftZeroBlock (n : ℕ) (b : Fin 5) : ℚ[X] :=
  rising ((zeroStart b : ℚ) * n + 1) (zeroLength b * n)

def rightZeroBlock (n : ℕ) (b : Fin 5) : ℚ[X] :=
  rising (2 * (center n : ℚ) - (zeroEnd b : ℚ) * n) (zeroLength b * n)

def numerator (n : ℕ) : ℚ[X] :=
  (X + C (center n : ℚ)) *
    ∏ b : Fin 5, leftZeroBlock n b * rightZeroBlock n b

def denominatorBlock (n : ℕ) (b : Fin 10) : ℚ[X] :=
  rising (((18 + offsets b) * n + 1 : ℕ) : ℚ) ((46 - 2 * offsets b) * n + 1)

def denominator (n : ℕ) : ℚ[X] := ∏ b : Fin 10, denominatorBlock n b

def normalization (n : ℕ) : ℚ :=
  2 * (∏ b : Fin 10, (((46 - 2 * offsets b) * n).factorial : ℚ)) /
    ∏ b : Fin 5, (((zeroLength b * n).factorial : ℚ) ^ 2)

def entryKernel (n i j : ℕ) (x : ℝ) : ℝ :=
  (normalization n : ℝ) * (numerator n).eval₂ (Rat.castHom ℝ) x /
    (denominator n).eval₂ (Rat.castHom ℝ) x *
    (evenBasis i).eval₂ (Rat.castHom ℝ) (x + center n) *
    (evenBasis j).eval₂ (Rat.castHom ℝ) (x + center n)

def fourFunctional (n : ℕ) : Matrix (Fin (fourRank n)) (Fin (fourRank n)) ℝ :=
  fun i j => ∑' v : ℕ, iteratedDeriv 4 (entryKernel n i j) ((v : ℝ) - 10 * n) / 24

def FourZetaIrrational : Prop :=
  ∃ s ∈ fourWeights, Irrational ((riemannZeta (s : ℂ)).re)

theorem fourWeights_index (i : Fin 4) : 7 + 2 * i.val ∈ fourWeights := by
  fin_cases i <;> norm_num [fourWeights]

end OddZetaFour.G46

