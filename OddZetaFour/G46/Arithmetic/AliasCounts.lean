import OddZetaFour.G46.Arithmetic.ResidueCounts
import OddZetaFour.G46.Arithmetic.KernelWeights

/-! Exact interval counts for the two frozen numerator arms. -/

noncomputable section

open Finset

namespace OddZetaFour.G46.Arithmetic

/-- The descending address list b, b−1,…,b−(L−1) gives the half-open
integer interval (b−L,b] used by the certificate's floor counter. -/
theorem descendingAliasCount_eq_hits (p L : ℕ) (hp : 0 < p) (b x : ℤ) :
    (aliasCount p (range L) (fun j => x-(b-(j : ℤ))) : ℤ) =
      Certificate.hits (b-L) b x p := by
  rw [hits_eq_card (b-L) b x p hp (by omega)]
  unfold aliasCount
  congr 1
  apply Finset.card_bij (fun (j : ℕ) _ => b-(j : ℤ))
  · intro j hj
    obtain ⟨hjL, hd⟩ := mem_filter.mp hj
    have hj' := mem_range.mp hjL
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact Int.modEq_iff_dvd.mpr hd
  · intro i _ j _ he
    have hij : (i : ℤ) = j := by omega
    exact_mod_cast hij
  · intro u hu
    obtain ⟨huI, huMod⟩ := mem_filter.mp hu
    obtain ⟨hlu, hub⟩ := mem_Ioc.mp huI
    let j := (b-u).toNat
    have hj : (j : ℤ) = b-u := Int.toNat_of_nonneg (by omega)
    have hbj : b-(j : ℤ) = u := by omega
    refine ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, hbj⟩
    change (p : ℤ) ∣ x-(b-(j : ℤ))
    rw [hbj]
    exact Int.modEq_iff_dvd.mp huMod

def zeroRadiusLow (b : Fin 5) : ℤ := 41-(zeroEnd b : ℤ)

def zeroRadiusHigh (b : Fin 5) : ℤ := 41-zeroStart b

theorem zeroLength_eq_radii (b : Fin 5) :
    (zeroLength b : ℤ) = zeroRadiusHigh b-zeroRadiusLow b := by
  fin_cases b <;> decide +kernel

/-- The reflection translates the negative arm's half-open interval by
one lattice address. The two endpoints are displayed explicitly. -/
theorem numeratorAliasCount_eq_hits (n p : ℕ) (hp : 0 < p) (t : ℤ) :
    (numeratorAliasCount n p t : ℤ) = ∑ b : Fin 5,
      (Certificate.hits (zeroRadiusLow b*n) (zeroRadiusHigh b*n) (t+center n) p +
       Certificate.hits (-zeroRadiusHigh b*n-1) (-zeroRadiusLow b*n-1) (t+center n) p) := by
  unfold numeratorAliasCount
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro b _
  rw [Nat.cast_add]
  have hn : (center n : ℤ) = 41*(n : ℤ)+1 := by simp [center]
  have hleft (j : ℕ) :
      leftFactorConstant n b t j = (t+center n)-(zeroRadiusHigh b*n-(j : ℤ)) := by
    unfold leftFactorConstant leftStartAddress zeroRadiusHigh
    rw [hn]
    ring
  have hright (j : ℕ) :
      rightFactorConstant n b t j = (t+center n)-(-zeroRadiusLow b*n-1-(j : ℤ)) := by
    unfold rightFactorConstant rightStartAddress zeroRadiusLow
    rw [hn]
    ring
  rw [funext hleft, funext hright]
  rw [descendingAliasCount_eq_hits p _ hp, descendingAliasCount_eq_hits p _ hp]
  have ha : zeroRadiusHigh b*n-(zeroLength b*n : ℕ) = zeroRadiusLow b*n := by
    rw [Nat.cast_mul, zeroLength_eq_radii]
    ring
  have hb : -zeroRadiusLow b*n-1-(zeroLength b*n : ℕ) = -zeroRadiusHigh b*n-1 := by
    rw [Nat.cast_mul, zeroLength_eq_radii]
    ring
  rw [ha, hb]

private theorem ediv_pred_of_not_dvd {x p : ℤ} (hp : 0 < p) (hx : ¬p ∣ x) :
    (x-1)/p = x/p := by
  have hlo := Int.ediv_mul_le x hp.ne'
  have hhi := Int.lt_ediv_add_one_mul_self x hp
  apply (Int.ediv_eq_iff_of_pos hp).mpr
  have hne : x/p*p ≠ x := fun h => hx ⟨x/p, h.symm.trans (mul_comm _ _)⟩
  have hlt : x/p*p < x := lt_of_le_of_ne hlo hne
  exact ⟨by omega, by nlinarith only [hhi]⟩

/-- Moving both endpoints back one step changes the count only on their
two residue classes. These are the discrete wall addresses. -/
theorem hits_shift_back_eq_off_endpoints (lo hi t p : ℤ) (hp : 0 < p)
    (hl : ¬p ∣ lo-t) (hh : ¬p ∣ hi-t) :
    Certificate.hits (lo-1) (hi-1) t p = Certificate.hits lo hi t p := by
  unfold Certificate.hits
  rw [show hi-1-t = hi-t-1 by ring, show lo-1-t = lo-t-1 by ring,
    ediv_pred_of_not_dvd hp hh, ediv_pred_of_not_dvd hp hl]

end OddZetaFour.G46.Arithmetic

