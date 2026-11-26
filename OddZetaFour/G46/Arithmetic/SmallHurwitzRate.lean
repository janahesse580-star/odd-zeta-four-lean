import OddZetaFour.G46.Arithmetic.HurwitzTail
import OddZetaFour.G46.Arithmetic.SmallBandRate

/-! The frozen twenty-term integer witnesses bound the two actual real
Hurwitz series. -/

noncomputable section

open Finset
open OddZetaFour.G46.Certificate

namespace OddZetaFour.G46.Arithmetic

private theorem validHurwitzData_le (d K k x : ℕ) (hd : 0<d) (hK : 0<K) (hx : d<x)
    (ws : List (ℕ × ℕ))
    (h : ValidHurwitzData d (K*d*d) (K*d*d*d) (K*d) (K*d*d) k x ws) :
    (∑ j ∈ range k, (d : ℝ)^2/((x+j*d : ℕ) : ℝ)^2) +
        (d : ℝ)/((x+k*d-d : ℕ) : ℝ) ≤ ((ws.map Prod.fst).sum : ℝ)/K ∧
    (∑ j ∈ range k, (d : ℝ)^3/((x+j*d : ℕ) : ℝ)^3) +
        (d : ℝ)^2/(2*((x+k*d-d : ℕ) : ℝ)^2) ≤ ((ws.map Prod.snd).sum : ℝ)/K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  induction k generalizing x ws with
  | zero =>
    rcases ws with _ | ⟨⟨u,v⟩, ws⟩
    · simp [ValidHurwitzData] at h
    rcases ws with _ | ⟨w,ws⟩
    · have hh : K*d ≤ u*(x-d) ∧ K*d*d ≤ v*(2*(x-d)*(x-d)) := h
      have hy : (0 : ℝ) < ((x-d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hx
      simp only [range_zero,Finset.sum_empty,zero_add,zero_mul,add_zero,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil]
      constructor
      · apply (div_le_div_iff₀ hy hK').mpr
        have hh' : (K : ℝ)*d ≤ (u : ℝ)*((x-d : ℕ) : ℝ) := by exact_mod_cast hh.1
        linarith only [hh',mul_comm (d : ℝ) K]
      · apply (div_le_div_iff₀ (by positivity) hK').mpr
        have hh' :
            (K : ℝ)*d*d ≤ (v : ℝ)*(2*((x-d : ℕ) : ℝ)*((x-d : ℕ) : ℝ)) := by
          exact_mod_cast hh.2
        nlinarith only [hh']
    · simp [ValidHurwitzData] at h
  | succ k ih =>
    rcases ws with _ | ⟨⟨u,v⟩, ws⟩
    · simp [ValidHurwitzData] at h
    have hh : K*d*d ≤ u*x*x ∧ K*d*d*d ≤ v*(x*x*x) ∧
        ValidHurwitzData d (K*d*d) (K*d*d*d) (K*d) (K*d*d) k (x+d) ws := h
    obtain ⟨hs2,hs3⟩ := ih (x+d) (by omega) ws hh.2.2
    have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0<x by omega)
    have h2 : (d : ℝ)^2/(x : ℝ)^2 ≤ (u : ℝ)/K := by
      rw [div_le_div_iff₀ (by positivity) hK']
      have hh' : (K : ℝ)*d*d ≤ (u : ℝ)*x*x := by exact_mod_cast hh.1
      nlinarith only [hh']
    have h3 : (d : ℝ)^3/(x : ℝ)^3 ≤ (v : ℝ)/K := by
      rw [div_le_div_iff₀ (by positivity) hK']
      have hh' : (K : ℝ)*d*d*d ≤ (v : ℝ)*((x : ℝ)*x*x) := by exact_mod_cast hh.2.1
      nlinarith only [hh']
    have he (j : ℕ) : x+(j+1)*d = (x+d)+j*d := by ring
    have he' : x+(k+1)*d-d = ((x+d)+k*d)-d := by rw [he]
    constructor
    · rw [sum_range_succ',he']
      simp only [he,zero_mul,add_zero,List.map_cons,List.sum_cons,Nat.cast_add,add_div]
      simp only [Nat.cast_add] at hs2
      linarith only [hs2,h2]
    · rw [sum_range_succ',he']
      simp only [he,zero_mul,add_zero,List.map_cons,List.sum_cons,Nat.cast_add,add_div]
      simp only [Nat.cast_add] at hs3
      linarith only [hs3,h3]

/-- An accepted small-band row supplies explicit upper bounds of the
square and cube Hurwitz sums at its left frequency tile endpoint. -/
theorem small_check_hurwitz_series_bounds {r : SmallRow} (ok : checkSmallRow r = true)
    (hd : 0<r.a.den) :
    let a : ℝ := (smallHurwitzStart r : ℝ)/(r.a.den : ℝ)
    (∑' j : ℕ, 1/(a+j)^2) ≤ ((r.hurwitz.map Prod.fst).sum : ℝ)/(10^26) ∧
    (∑' j : ℕ, 1/(a+j)^3) ≤ ((r.hurwitz.map Prod.snd).sum : ℝ)/(10^26) := by
  let x := smallHurwitzStart r
  let d := r.a.den
  let a : ℝ := (x : ℝ)/d
  have hx : d<x := by
    unfold x d smallHurwitzStart
    split_ifs with h
    · omega
    · omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ha : 0<a := div_pos (by exact_mod_cast (show 0<x by omega)) hd'
  obtain ⟨h2,h3⟩ := validHurwitzData_le d (10^26) 20 x hd (by decide) hx r.hurwitz
    (small_check_sound ok).2.2.1
  change (∑' j : ℕ, 1/(a+j)^2) ≤ ((r.hurwitz.map Prod.fst).sum : ℝ)/(10^26) ∧
    (∑' j : ℕ, 1/(a+j)^3) ≤ ((r.hurwitz.map Prod.snd).sum : ℝ)/(10^26)
  have hsum (j e : ℕ) :
      (d : ℝ)^e/((x+j*d : ℕ) : ℝ)^e = 1/(a+j)^e := by
    have he : a+j = ((x+j*d : ℕ) : ℝ)/d := by
      dsimp [a]
      push_cast
      field_simp [hd'.ne']
    rw [he,div_pow,one_div_div]
  have htail : (x+20*d-d : ℕ) = x+19*d := by omega
  have ht : a+19 = ((x+19*d : ℕ) : ℝ)/d := by
    dsimp [a]
    push_cast
    field_simp [hd'.ne']
  rw [htail, Finset.sum_congr rfl (fun j _ => hsum j 2), Nat.cast_pow,
    Nat.cast_ofNat] at h2
  rw [htail, Finset.sum_congr rfl (fun j _ => hsum j 3), Nat.cast_pow,
    Nat.cast_ofNat] at h3
  constructor
  · refine (hurwitz_sq_twenty_le a ha).trans ?_
    rw [ht,one_div_div]
    exact h2
  · refine (hurwitz_cube_twenty_le a ha).trans ?_
    rw [ht,div_pow,← mul_div_assoc,one_div_div]
    exact h3

end OddZetaFour.G46.Arithmetic
