import OddZetaFour.G46.Padic.Stage2B.FoldedMoments

/-! The only poles in the signed collision residue class are the two near factors. -/

namespace OddZetaFour.G46.Padic

theorem poleDifference_of_dvd {n k l : ℕ}
    (hk : k ∈ kernelPoleSet n) (hl : l ∈ kernelPoleSet n)
    (hd : (windowPrime n : ℤ) ∣ (l : ℤ)-k) :
    (l : ℤ)-k = -(windowPrime n : ℤ) ∨ (l : ℤ)-k = 0 ∨
      (l : ℤ)-k = (windowPrime n : ℤ) := by
  obtain ⟨hkl,hku⟩ := (mem_kernelPoleSet_iff n k).mp hk
  obtain ⟨hll,hlu⟩ := (mem_kernelPoleSet_iff n l).mp hl
  obtain ⟨a,ha⟩ := hd
  have hn : 0 ≤ (windowPrime n : ℤ) := Int.natCast_nonneg _
  have hlow : -1 ≤ a := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left (show a ≤ -2 by omega) hn
    simp only [windowPrime,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_neg] at hm ha
    omega
  have hhigh : a ≤ 1 := by
    by_contra! h
    have hm := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ a by omega) hn
    simp only [windowPrime,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hm ha
    omega
  have ha' : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rcases ha' with rfl | rfl | rfl
  · exact Or.inl (by simpa using ha)
  · exact Or.inr (Or.inl (by simpa using ha))
  · exact Or.inr (Or.inr (by simpa using ha))

theorem collisionPole_addresses {n r : ℕ} (hr : r ≤ 39*n/2) (halias : 16*n < r) :
    center n-r ∈ kernelPoleSet n ∧ center n+(windowPrime n-r) ∈ kernelPoleSet n := by
  simp only [mem_kernelPoleSet_iff,center,windowPrime]
  omega

theorem collisionPole_far_noncongruent {n r l : ℕ} (hr : r ≤ 39*n/2) (halias : 16*n < r)
    (hl : l ∈ kernelPoleSet n) (hleft : l ≠ center n-r)
    (hright : l ≠ center n+(windowPrime n-r)) :
    (¬ (windowPrime n : ℤ) ∣ (l : ℤ)-(center n-r : ℕ)) ∧
    (¬ (windowPrime n : ℤ) ∣ (l : ℤ)-(center n+(windowPrime n-r) : ℕ)) := by
  obtain ⟨ha,hb⟩ := collisionPole_addresses hr halias
  have hbounds := (mem_kernelPoleSet_iff n l).mp hl
  have hrC : r ≤ center n := by unfold center; omega
  have hrp : r ≤ windowPrime n := by unfold windowPrime; omega
  refine ⟨?_,?_⟩
  · intro hd
    obtain hh | hh | hh := poleDifference_of_dvd ha hl hd <;>
      simp only [Nat.cast_sub hrC, Nat.cast_sub hrp,Nat.cast_add,center,windowPrime,
        Nat.cast_mul,Nat.cast_ofNat] at hh <;> simp only [center,windowPrime] at hleft hright <;> omega
  · intro hd
    obtain hh | hh | hh := poleDifference_of_dvd hb hl hd <;>
      simp only [Nat.cast_sub hrC, Nat.cast_sub hrp,Nat.cast_add,center,windowPrime,
        Nat.cast_mul,Nat.cast_ofNat] at hh <;> simp only [center,windowPrime] at hleft hright <;> omega

theorem shortIntMultiple {p x : ℤ} (hp : 0 < p) (hlo : -2*p < x) (hhi : x < 2*p)
    (h : p ∣ x) : x = -p ∨ x = 0 ∨ x = p := by
  obtain ⟨a,ha⟩ := h
  have h₁ : -1 ≤ a := by
    by_contra! he
    have hh := mul_le_mul_of_nonneg_left (show a ≤ -2 by omega) hp.le
    rw [← ha] at hh
    linarith
  have h₂ : a ≤ 1 := by
    by_contra! he
    have hh := mul_le_mul_of_nonneg_left (show (2 : ℤ) ≤ a by omega) hp.le
    rw [← ha] at hh
    linarith
  obtain rfl | rfl | rfl : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  · left; simpa using ha
  · right; left; simpa using ha
  · right; right; simpa using ha

theorem collisionSample_far {n r : ℕ} (hr : r ≤ 39*n/2) (_halias : 16*n < r)
    {u : ℤ} (hu : -31*(n : ℤ) ≤ u ∧ u ≤ 31*(n : ℤ))
    (ha : u ≠ (r : ℤ)-windowPrime n) (hb : u ≠ (r : ℤ)) :
    (¬ (windowPrime n : ℤ) ∣ u-((r : ℤ)-windowPrime n)) ∧
    (¬ (windowPrime n : ℤ) ∣ u-(r : ℤ)) := by
  have hp : (0 : ℤ) < windowPrime n := by unfold windowPrime; positivity
  refine ⟨?_,?_⟩
  · intro hd
    have he := shortIntMultiple hp (by simp [windowPrime]; omega) (by simp [windowPrime]; omega) hd
    simp only [windowPrime,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he ha
    omega
  · intro hd
    have he := shortIntMultiple hp (by simp [windowPrime]; omega) (by simp [windowPrime]; omega) hd
    simp only [windowPrime,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at he ha
    omega

end OddZetaFour.G46.Padic
