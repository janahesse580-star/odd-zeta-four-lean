import OddZetaFour.G46.PolynomialModel
import OddZetaSix.B40a.Padic.JetBlock
import Mathlib.Data.List.Nodup

/-! Parameter arithmetic for the G46 window with prime 39n+1. -/

open scoped BigOperators

namespace OddZetaFour.G46.Padic

def windowPrime (n : ℕ) : ℕ := 39 * n + 1

theorem window_even {n : ℕ} (hp : (windowPrime n).Prime) : n % 2 = 0 := by
  have hn : n ≠ 0 := by
    rintro rfl
    norm_num [windowPrime] at hp
  have hodd := hp.odd_of_ne_two (by unfold windowPrime; omega)
  obtain ⟨j, hj⟩ := hodd
  unfold windowPrime at hj
  omega

theorem window_n_ge {n : ℕ} (hp : (windowPrime n).Prime) : 2 ≤ n := by
  have hn : n ≠ 0 := by
    rintro rfl
    norm_num [windowPrime] at hp
  have he := window_even hp
  omega

theorem windowPrime_ge {n : ℕ} (hp : (windowPrime n).Prime) : 79 ≤ windowPrime n := by
  have hn := window_n_ge hp
  unfold windowPrime
  omega

inductive WindowZone
  | regular | isoTwo | isoOne | isoZero | alias94 | alias84 | alias75 | alias66
  deriving DecidableEq, Repr

open WindowZone

def zoneAt (n r : ℕ) : WindowZone :=
  if r ≤ 8*n then regular else
  if r ≤ 9*n then isoTwo else
  if r ≤ 10*n then isoOne else
  if r ≤ 16*n then isoZero else
  if r ≤ 17*n then alias94 else
  if r ≤ 18*n then alias84 else
  if r ≤ 19*n then alias75 else alias66

def zoneLo (n : ℕ) : WindowZone → ℕ
  | regular => 0
  | isoTwo => 8*n+1
  | isoOne => 9*n+1
  | isoZero => 10*n+1
  | alias94 => 16*n+1
  | alias84 => 17*n+1
  | alias75 => 18*n+1
  | alias66 => 19*n+1

def zoneHi (n : ℕ) : WindowZone → ℕ
  | regular => 8*n
  | isoTwo => 9*n
  | isoOne => 10*n
  | isoZero => 16*n
  | alias94 => 17*n
  | alias84 => 18*n
  | alias75 => 19*n
  | alias66 => 39*n/2

def zoneRadii (n : ℕ) (z : WindowZone) : Finset ℕ :=
  Finset.Icc (zoneLo n z) (zoneHi n z)

def zoneSize (n : ℕ) : WindowZone → ℕ
  | regular => 8*n+1
  | isoTwo | isoOne | alias94 | alias84 | alias75 => n
  | isoZero => 6*n
  | alias66 => n/2

def zoneHead : WindowZone → ℕ
  | regular => 0
  | isoTwo => 3
  | isoOne => 4
  | isoZero => 5
  | alias94 | alias84 => 9
  | alias75 | alias66 => 10

/-- The target valuation of the selected local head in each zone.
The arithmetic sum here is independent of the local matrix construction. -/
def zoneHeadVal : WindowZone → ℤ
  | regular => 0
  | isoTwo => -12
  | isoOne => -16
  | isoZero => -20
  | alias94 => -27
  | alias84 => -18
  | alias75 | alias66 => -10

def selectedZones : List WindowZone :=
  [isoTwo, isoOne, isoZero, alias94, alias84, alias75, alias66]

theorem mem_zoneRadii_iff {n r : ℕ} {z : WindowZone} (hr : r ≤ 39*n/2) :
    r ∈ zoneRadii n z ↔ zoneAt n r = z := by
  cases z <;> simp only [zoneRadii, Finset.mem_Icc, zoneLo, zoneHi, zoneAt] <;>
    split_ifs <;> simp_all <;> omega

theorem mem_zoneRadii_le {n r : ℕ} {z : WindowZone} (hr : r ∈ zoneRadii n z) :
    r ≤ 39*n/2 := by
  have hu := (Finset.mem_Icc.mp hr).2
  cases z <;> simp only [zoneHi] at hu <;> omega

theorem zoneRadii_card (n : ℕ) (z : WindowZone) :
    (zoneRadii n z).card = zoneSize n z := by
  rw [zoneRadii, Nat.card_Icc]
  cases z <;> simp only [zoneSize, zoneLo, zoneHi] <;> omega

theorem zoneHead_total {n : ℕ} (hp : (windowPrime n).Prime) :
    (selectedZones.map (fun z => zoneSize n z * zoneHead z)).sum = fourRank n := by
  have he := window_even hp
  simp [selectedZones, zoneSize, zoneHead, fourRank]
  omega

theorem zoneHeadVal_total {n : ℕ} (hp : (windowPrime n).Prime) :
    (selectedZones.map (fun z => (zoneSize n z : ℤ) * zoneHeadVal z)).sum = -208 * (n : ℤ) := by
  have he := window_even hp
  simp [selectedZones, zoneSize, zoneHeadVal]
  omega

private theorem val_prod {ι : Type} {p : ℕ} [Fact p.Prime] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ i ∈ s, a i ≠ 0) :
    padicValRat p (∏ i ∈ s, a i) = ∑ i ∈ s, padicValRat p (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
      have hti : ∀ j ∈ t, a j ≠ 0 := fun j hj => ha j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert hit, Finset.sum_insert hit,
        padicValRat.mul (ha i (Finset.mem_insert_self i t)) (Finset.prod_ne_zero_iff.mpr hti),
        ih hti]

private theorem poleFactorial_val {n : ℕ} (hp : (windowPrime n).Prime) (b : Fin 10) :
    padicValRat (windowPrime n) (((46 - 2 * offsets b) * n).factorial : ℚ) =
      if b.val < 6 then 1 else 0 := by
  let _ : Fact (windowPrime n).Prime := ⟨hp⟩
  have hn := window_n_ge hp
  have hbd : (46 - 2 * offsets b) * n < 2 * windowPrime n := by
    fin_cases b <;> norm_num [offsets, windowPrime] <;> omega
  rw [padicValRat.of_nat, OddZetaSix.B40a.factorial_val_lt_twice _ _ hbd]
  fin_cases b <;> norm_num [offsets, windowPrime] <;> omega

theorem zone_zeroLengths : zeroLength = ![10, 11, 12, 14, 16] := by
  funext b
  fin_cases b <;> decide +kernel

private theorem zeroFactorial_val {n : ℕ} (hp : (windowPrime n).Prime) (b : Fin 5) :
    padicValRat (windowPrime n) (((zeroLength b * n).factorial : ℚ) ^ 2) = 0 := by
  let _ : Fact (windowPrime n).Prime := ⟨hp⟩
  have hn := window_n_ge hp
  have hbd : zeroLength b * n < windowPrime n := by
    rw [zone_zeroLengths]
    fin_cases b <;> norm_num [windowPrime] <;> omega
  rw [padicValRat.pow, padicValRat.of_nat,
    OddZetaSix.B40a.factorial_val_lt_twice _ _ (by omega), ite_eq_right (not_le_of_gt hbd)]
  norm_num

/-- The actual factorial normalization from Model.lean has valuation six. -/
theorem normalization_val {n : ℕ} (hp : (windowPrime n).Prime) :
    padicValRat (windowPrime n) (normalization n) = 6 := by
  let _ : Fact (windowPrime n).Prime := ⟨hp⟩
  have hp2 : 2 < windowPrime n := by have := windowPrime_ge hp; omega
  have h2 : padicValRat (windowPrime n) (2 : ℚ) = 0 := by
    have hz : padicValNat (windowPrime n) 2 = 0 :=
      padicValNat.eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hp2)
    simpa [hz] using (padicValRat_of_nat (p := windowPrime n) 2).symm
  unfold normalization
  rw [padicValRat.div (by positivity) (by positivity), padicValRat.mul (by positivity) (by positivity),
    h2, val_prod _ _ (fun _ _ => by positivity), val_prod _ _ (fun _ _ => by positivity)]
  simp_rw [poleFactorial_val hp, zeroFactorial_val hp]
  rw [show (∑ b : Fin 10, if b.val < 6 then (1 : ℤ) else 0) = 6 by decide +kernel]
  simp

/-- A centered pole in block b has signed coordinate between −R and R. -/
def poleRadius (n : ℕ) (b : Fin 10) : ℕ := (23 - offsets b) * n

def poleMultiplicity (n r : ℕ) : ℕ :=
  ∑ b : Fin 10, if r ≤ poleRadius n b then 1 else 0

private theorem count_progression (k start len : ℕ) :
    ((List.range len).map (fun j => start + j)).count k =
      if start ≤ k ∧ k < start + len then 1 else 0 := by
  have hm : k ∈ (List.range len).map (fun j => start + j) ↔
      start ≤ k ∧ k < start + len := by
    rw [List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨by omega, by have := List.mem_range.mp hj; omega⟩
    · rintro ⟨ha, hb⟩
      exact ⟨k-start, List.mem_range.mpr (by omega), by omega⟩
  have hn : ((List.range len).map (fun j => start + j)).Nodup :=
    List.Nodup.map (fun _ _ h => by omega) List.nodup_range
  split_ifs with h
  · exact List.count_eq_one_of_mem hn (hm.mpr h)
  · exact List.count_eq_zero_of_not_mem (fun hmem => h (hm.mp hmem))

private theorem poleOrder_blocks (n k : ℕ) :
    poleOrder n k = ∑ b : Fin 10,
      if (18 + offsets b)*n + 1 ≤ k ∧
        k < (18 + offsets b)*n + 1 + ((46-2*offsets b)*n+1) then 1 else 0 := by
  unfold poleOrder poleList
  rw [List.count_flatMap, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, count_progression]

/-- At the positive centered site r, the multiplicity is the order in the Model pole list. -/
theorem poleOrder_center_sub (n r : ℕ) (hr : r ≤ center n) :
    poleOrder n (center n-r) = poleMultiplicity n r := by
  rw [poleOrder_blocks]
  unfold poleMultiplicity
  apply Finset.sum_congr rfl
  intro b _
  have h : ((18 + offsets b)*n + 1 ≤ center n-r ∧
      center n-r < (18 + offsets b)*n + 1 + ((46-2*offsets b)*n+1)) ↔
      r ≤ poleRadius n b := by
    fin_cases b <;> norm_num [offsets, center, poleRadius] at * <;> omega
  simp only [h]

/-- At the negative centered site −r, the multiplicity is the order in the Model pole list. -/
theorem poleOrder_center_add (n r : ℕ) :
    poleOrder n (center n+r) = poleMultiplicity n r := by
  rw [poleOrder_blocks]
  unfold poleMultiplicity
  apply Finset.sum_congr rfl
  intro b _
  have h : ((18 + offsets b)*n + 1 ≤ center n+r ∧
      center n+r < (18 + offsets b)*n + 1 + ((46-2*offsets b)*n+1)) ↔
      r ≤ poleRadius n b := by
    fin_cases b <;> norm_num [offsets, center, poleRadius] <;> omega
  simp only [h]

private theorem poleMultiplicity_formula (n r : ℕ) :
    poleMultiplicity n r =
      4*(if r ≤ 23*n then 1 else 0) +
      (if r ≤ 21*n then 1 else 0) + (if r ≤ 20*n then 1 else 0) +
      (if r ≤ 19*n then 1 else 0) + (if r ≤ 18*n then 1 else 0) +
      (if r ≤ 17*n then 1 else 0) + (if r ≤ 16*n then 1 else 0) := by
  simp only [poleMultiplicity, poleRadius, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [offsets]
  by_cases h : r ≤ 23*n <;> simp [h] <;> first | ring | (split_ifs <;> omega)

def zonePoleMultiplicity : WindowZone → ℕ × ℕ
  | regular | isoTwo | isoOne | isoZero => (10, 0)
  | alias94 => (9, 4)
  | alias84 => (8, 4)
  | alias75 => (7, 5)
  | alias66 => (6, 6)

/-- Orders at the two actual Model pole indices of one folded class. -/
theorem zone_poleOrders {n r : ℕ} (hr : r ≤ 39*n/2) :
    (poleOrder n (center n-r), poleOrder n (center n+(windowPrime n-r))) =
      zonePoleMultiplicity (zoneAt n r) := by
  rw [poleOrder_center_sub _ _ (by unfold center; omega), poleOrder_center_add]
  generalize hz : zoneAt n r = z
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ((mem_zoneRadii_iff hr).mpr hz)
  cases z <;> simp only [zoneLo, zoneHi] at hl hu <;>
    simp only [zonePoleMultiplicity, poleMultiplicity_formula, windowPrime, Prod.mk.injEq] <;>
    (repeat' first | omega | split)

/-- The squared folded nodes are pairwise distinct in the residue field. -/
theorem squareNodes_injective {n r s : ℕ} (hp : (windowPrime n).Prime)
    (hr : r ≤ 39*n/2) (hs : s ≤ 39*n/2)
    (heq : (r : ZMod (windowPrime n)) ^ 2 = (s : ZMod (windowPrime n)) ^ 2) : r = s := by
  let _ : Fact (windowPrime n).Prime := ⟨hp⟩
  have hrp : r < windowPrime n := by unfold windowPrime; omega
  have hsp : s < windowPrime n := by unfold windowPrime; omega
  have hrs : r+s < windowPrime n := by unfold windowPrime; omega
  have hh : ((r : ZMod (windowPrime n)) - s) * ((r : ZMod (windowPrime n)) + s) = 0 := by
    calc
      _ = (r : ZMod (windowPrime n))^2 - (s : ZMod (windowPrime n))^2 := by ring
      _ = 0 := sub_eq_zero.mpr heq
  rcases mul_eq_zero.mp hh with hsame | hopp
  · have hmod := (ZMod.natCast_eq_natCast_iff' r s (windowPrime n)).mp (sub_eq_zero.mp hsame)
    simpa [Nat.mod_eq_of_lt hrp, Nat.mod_eq_of_lt hsp] using hmod
  · have hcast : ((r + s : ℕ) : ZMod (windowPrime n)) = 0 := by simpa using hopp
    have hdvd := (ZMod.natCast_eq_zero_iff (r+s) (windowPrime n)).mp hcast
    have hzero : r+s = 0 := by
      by_contra h
      exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) hrs hdvd
    omega

/-- The positive side of each centered zero pair is (lower*n, upper*n]. -/
def zeroLower (b : Fin 5) : ℕ := 41 - zeroEnd b
def zeroUpper (b : Fin 5) : ℕ := (41 - zeroStart b).toNat

private theorem zeroLower_values : zeroLower = ![31, 31, 31, 30, 29] := by
  funext b
  fin_cases b <;> decide +kernel

private theorem zeroUpper_values : zeroUpper = ![41, 42, 43, 44, 45] := by
  funext b
  fin_cases b <;> decide +kernel

/-- The positive centered roots of the actual Model left zero block. -/
theorem leftZeroBlock_root_iff (n r : ℕ) (b : Fin 5) :
    (leftZeroBlock n b).eval ((r : ℚ) - (center n : ℚ)) = 0 ↔
      zeroLower b*n < r ∧ r ≤ zeroUpper b*n := by
  unfold leftZeroBlock OddZetaSix.rising
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Finset.mem_range]
  have hcast (j : ℕ) :
      (r : ℚ) - (center n : ℚ) + ((zeroStart b : ℚ) * n + 1 + j) = 0 ↔
      (r : ℤ) - (center n : ℤ) + (zeroStart b * n + 1 + j) = 0 := by
    constructor <;> intro h <;> exact_mod_cast h
  simp_rw [hcast]
  rw [zeroLower_values, zeroUpper_values, zone_zeroLengths]
  constructor
  · rintro ⟨j, hj, hr⟩
    fin_cases b <;> norm_num [center, zeroStart] at * <;> omega
  · rintro ⟨hl, hu⟩
    refine ⟨zeroUpper b*n-r, ?_, ?_⟩
    all_goals fin_cases b <;> norm_num [center, zeroStart, zeroUpper_values] at * <;> omega

/-- The reflected negative centered roots of the actual Model right zero block. -/
theorem rightZeroBlock_root_iff (n r : ℕ) (b : Fin 5) :
    (rightZeroBlock n b).eval (-(r : ℚ) - (center n : ℚ)) = 0 ↔
      zeroLower b*n < r ∧ r ≤ zeroUpper b*n := by
  unfold rightZeroBlock OddZetaSix.rising
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Finset.mem_range]
  have hcast (j : ℕ) :
      -(r : ℚ) - (center n : ℚ) + (2*(center n : ℚ) - (zeroEnd b : ℚ)*n+j) = 0 ↔
      -(r : ℤ) - (center n : ℤ) + (2*(center n : ℤ) - (zeroEnd b : ℤ)*n+j) = 0 := by
    constructor <;> intro h <;> exact_mod_cast h
  simp_rw [hcast]
  rw [zeroLower_values, zeroUpper_values, zone_zeroLengths]
  constructor
  · rintro ⟨j, hj, hr⟩
    fin_cases b <;> norm_num [center, zeroEnd] at * <;> omega
  · rintro ⟨hl, hu⟩
    refine ⟨r-(zeroLower b*n+1), ?_, ?_⟩
    all_goals fin_cases b <;> norm_num [center, zeroEnd, zeroLower_values] at * <;> omega

def zeroMultiplicity (n r : ℕ) : ℕ :=
  ∑ b : Fin 5, if zeroLower b*n < r ∧ r ≤ zeroUpper b*n then 1 else 0

theorem zeroMultiplicity_eq_left (n r : ℕ) :
    (∑ b : Fin 5, if (leftZeroBlock n b).eval ((r : ℚ) - (center n : ℚ)) = 0 then 1 else 0) =
      zeroMultiplicity n r := by
  simp_rw [leftZeroBlock_root_iff, zeroMultiplicity]

theorem zeroMultiplicity_eq_right (n r : ℕ) :
    (∑ b : Fin 5, if (rightZeroBlock n b).eval (-(r : ℚ) - (center n : ℚ)) = 0 then 1 else 0) =
      zeroMultiplicity n r := by
  simp_rw [rightZeroBlock_root_iff, zeroMultiplicity]

private theorem zeroMultiplicity_formula (n r : ℕ) :
    zeroMultiplicity n r =
      (if 31*n < r ∧ r ≤ 41*n then 1 else 0) +
      (if 31*n < r ∧ r ≤ 42*n then 1 else 0) +
      (if 31*n < r ∧ r ≤ 43*n then 1 else 0) +
      (if 30*n < r ∧ r ≤ 44*n then 1 else 0) +
      (if 29*n < r ∧ r ≤ 45*n then 1 else 0) := by
  simp only [zeroMultiplicity, zeroLower_values, zeroUpper_values, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] <;> first | ring | (split_ifs <;> omega)

theorem zeroMultiplicity_local {n r : ℕ} (hr : r ≤ 39*n/2) :
    zeroMultiplicity n r = 0 := by
  rw [zeroMultiplicity_formula]
  repeat' first | omega | split

/-- Zero count at the singular evaluation point with centered coordinate r−p. -/
theorem zeroMultiplicity_minus {n r : ℕ} (hn : 0 < n) (hr : r ≤ 39*n/2) :
    zeroMultiplicity n (windowPrime n-r) =
      3*(if r ≤ 8*n then 1 else 0) + (if r ≤ 9*n then 1 else 0) +
      (if r ≤ 10*n then 1 else 0) := by
  have h31 (k : ℕ) (hk : 41*n ≤ k) :
      31*n < windowPrime n-r ∧ windowPrime n-r ≤ k ↔ r ≤ 8*n := by
    unfold windowPrime
    omega
  have h30 : 30*n < windowPrime n-r ∧ windowPrime n-r ≤ 44*n ↔ r ≤ 9*n := by
    unfold windowPrime
    omega
  have h29 : 29*n < windowPrime n-r ∧ windowPrime n-r ≤ 45*n ↔ r ≤ 10*n := by
    unfold windowPrime
    omega
  simp only [zeroMultiplicity_formula, h31 (41*n) (by omega), h31 (42*n) (by omega),
    h31 (43*n) (by omega), h30, h29]
  split_ifs <;> omega

/-- Zero count at the positive alias with centered coordinate p+r. -/
theorem zeroMultiplicity_plus (n r : ℕ) :
    zeroMultiplicity n (windowPrime n+r) =
      (if r < 2*n then 1 else 0) + (if r < 3*n then 1 else 0) +
      (if r < 4*n then 1 else 0) + (if r < 5*n then 1 else 0) +
      (if r < 6*n then 1 else 0) := by
  have h (a b : ℕ) (ha : a ≤ 31) :
      a*n < windowPrime n+r ∧ windowPrime n+r ≤ (39+b)*n ↔ r < b*n := by
    have hmul : a*n ≤ 31*n := Nat.mul_le_mul_right n ha
    unfold windowPrime
    rw [Nat.add_mul]
    omega
  simp only [zeroMultiplicity_formula, h 31 2 (by decide),
    h 31 3 (by decide), h 31 4 (by decide),
    h 30 5 (by decide), h 29 6 (by decide)]

def zoneEvalZeroMultiplicity : WindowZone → ℕ
  | regular => 5
  | isoTwo => 2
  | isoOne => 1
  | isoZero | alias94 | alias84 | alias75 | alias66 => 0

theorem zone_evalZeroMultiplicity {n r : ℕ} (hn : 0 < n) (hr : r ≤ 39*n/2) :
    zeroMultiplicity n (windowPrime n-r) = zoneEvalZeroMultiplicity (zoneAt n r) := by
  rw [zeroMultiplicity_minus hn hr]
  generalize hz : zoneAt n r = z
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ((mem_zoneRadii_iff hr).mpr hz)
  cases z <;> simp only [zoneLo, zoneHi] at hl hu <;>
    simp only [zoneEvalZeroMultiplicity] <;> (repeat' first | omega | split)

theorem zone_collision_zero_free {n r : ℕ} (hn : 0 < n)
    (hr : r ≤ 39*n/2) (ha : 16*n < r) :
    zeroMultiplicity n r = 0 ∧ zeroMultiplicity n (windowPrime n-r) = 0 ∧
      zeroMultiplicity n (windowPrime n+r) = 0 := by
  refine ⟨zeroMultiplicity_local hr, ?_, ?_⟩
  · rw [zeroMultiplicity_minus hn hr]
    repeat' first | omega | split
  · rw [zeroMultiplicity_plus]
    repeat' first | omega | split

def windowZones : Finset WindowZone :=
  {regular, isoTwo, isoOne, isoZero, alias94, alias84, alias75, alias66}

private theorem mem_windowZones (z : WindowZone) : z ∈ windowZones := by
  cases z <;> simp [windowZones]

theorem zoneRadii_disjoint {n : ℕ} {z w : WindowZone} (h : z ≠ w) :
    Disjoint (zoneRadii n z) (zoneRadii n w) := by
  apply Finset.disjoint_left.mpr
  intro r hrz hrw
  have hr := mem_zoneRadii_le hrz
  exact h (((mem_zoneRadii_iff hr).mp hrz).symm.trans ((mem_zoneRadii_iff hr).mp hrw))

/-- Sum the actual folded-radius interval by its eight disjoint rooms. -/
theorem windowFold_sum {A : Type*} [AddCommMonoid A] (n : ℕ) (f : WindowZone → A) :
    (∑ r ∈ Finset.Icc 0 (39*n/2), f (zoneAt n r)) =
      ∑ z ∈ windowZones, zoneSize n z • f z := by
  have hcover : windowZones.biUnion (zoneRadii n) = Finset.Icc 0 (39*n/2) := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_Icc, zero_le, true_and]
    exact ⟨fun ⟨_, _, h⟩ => mem_zoneRadii_le h,
      fun h => ⟨zoneAt n r, mem_windowZones _, (mem_zoneRadii_iff h).mpr rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑windowZones : Set WindowZone) (zoneRadii n) := by
    intro z _ w _ hzw
    exact zoneRadii_disjoint hzw
  rw [← hcover, Finset.sum_biUnion hdisj]
  apply Finset.sum_congr rfl
  intro z _
  calc
    _ = ∑ _r ∈ zoneRadii n z, f z := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [(mem_zoneRadii_iff (mem_zoneRadii_le hr)).mp hr]
    _ = _ := by rw [Finset.sum_const, zoneRadii_card]

theorem windowHead_sum {n : ℕ} (hp : (windowPrime n).Prime) :
    (∑ r ∈ Finset.Icc 0 (39*n/2), zoneHead (zoneAt n r)) = fourRank n := by
  rw [windowFold_sum]
  simpa [windowZones, selectedZones, zoneHead, nsmul_eq_mul, add_assoc] using zoneHead_total hp

theorem windowHeadVal_sum {n : ℕ} (hp : (windowPrime n).Prime) :
    (∑ r ∈ Finset.Icc 0 (39*n/2), zoneHeadVal (zoneAt n r)) = -208 * (n : ℤ) := by
  rw [windowFold_sum]
  simpa [windowZones, selectedZones, zoneHeadVal, nsmul_eq_mul, add_assoc] using zoneHeadVal_total hp

/-- On the reflected local pole, exactly the radii above 8n reach the first
multiple of p in the concrete harmonic truncation. -/
theorem reflected_harmonic_p_iff (n r : ℕ) :
    windowPrime n ≤ center n+r-10*n-1 ↔ 8*n+1 ≤ r := by
  unfold windowPrime center
  omega

theorem local_harmonic_p_gt (n r : ℕ) :
    center n-r-10*n-1 < windowPrime n := by
  unfold windowPrime center
  omega

/-- A signed representative in the support of the zeros can only be r, r−p or r+p. -/
theorem window_alias_index {n r : ℕ} {j : ℤ} (hr : r ≤ 39*n/2)
    (hlo : -(45*(n : ℤ)) ≤ (r : ℤ)+j*(windowPrime n : ℤ))
    (hhi : (r : ℤ)+j*(windowPrime n : ℤ) ≤ 45*(n : ℤ)) :
    j = -1 ∨ j = 0 ∨ j = 1 := by
  by_contra h
  have hj : j ≤ -2 ∨ 2 ≤ j := by omega
  have hp : 0 ≤ (windowPrime n : ℤ) := Int.natCast_nonneg _
  rcases hj with hsmall | hlarge
  · have hmul := mul_le_mul_of_nonneg_right hsmall hp
    simp only [windowPrime, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hmul hlo
    omega
  · have hmul := mul_le_mul_of_nonneg_right hlarge hp
    simp only [windowPrime, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hmul hhi
    omega

end OddZetaFour.G46.Padic







