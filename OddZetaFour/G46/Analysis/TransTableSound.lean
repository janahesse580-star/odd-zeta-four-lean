import OddZetaFour.G46.Analysis.LogSound
import OddZetaFour.G46.Certificate.Analytic.FastTrans

/-! The table checker binds the low bits of each lookup to its reference
enclosure. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic

theorem smallTable_encloses {t : SmallTable} {spec : ℕ → Bounds} {f : ℕ → ℝ}
    {depth initial step k : ℕ}
    (h : t.check spec depth initial step = true) (hk : k < 2^depth)
    (hf : Encloses (spec (initial+step*k)) (f (initial+step*k))) :
    Encloses (t.lookup k) (f (initial+step*k)) := by
  induction t generalizing depth initial step k with
  | leaf q =>
    cases depth with
    | zero =>
      have H : q.lo ≤ (spec initial).lo ∧ (spec initial).hi ≤ q.hi :=
        of_decide_eq_true h
      have hz : k = 0 := by simpa using hk
      subst k
      simp only [Nat.mul_zero,Nat.add_zero,SmallTable.lookup] at hf ⊢
      have hl : (q.lo:ℝ) ≤ ((spec initial).lo:ℝ) := by exact_mod_cast H.1
      have hu : ((spec initial).hi:ℝ) ≤ (q.hi:ℝ) := by exact_mod_cast H.2
      exact ⟨hl.trans hf.1,hf.2.trans hu⟩
    | succ d => contradiction
  | node l r ihl ihr =>
    cases depth with
    | zero => contradiction
    | succ d =>
      change (l.check spec d initial (step*2) &&
        r.check spec d (initial+step) (step*2)) = true at h
      have hD : k/2 < 2^d := by rw [pow_succ] at hk; omega
      unfold SmallTable.lookup
      split_ifs with hm
      · have he : initial+step*2*(k/2) = initial+step*k := by
          have hK : 2*(k/2) = k := by omega
          rw [mul_assoc,hK]
        have hh := ihl (Bool.and_eq_true_iff.mp h).1 hD (he.symm ▸ hf)
        rwa [he] at hh
      · have hK : 2*(k/2)+1 = k := by omega
        have he : initial+step+step*2*(k/2) = initial+step*k := by
          calc
            _ = initial+step*(2*(k/2)+1) := by ring
            _ = _ := by rw [hK]
        have hh := ihr (Bool.and_eq_true_iff.mp h).2 hD (he.symm ▸ hf)
        rwa [he] at hh

theorem fastTrans_encloses_lnTwo {t : FastTrans} (h : t.check = true) :
    Encloses t.lnTwo (Real.log 2) := by
  have hc : t.lnTwo.lo ≤ Bounds.lnTwo.lo ∧ Bounds.lnTwo.hi ≤ t.lnTwo.hi ∧
      t.pi.lo ≤ Bounds.piBounds.lo ∧ Bounds.piBounds.hi ≤ t.pi.hi :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  have hl : (t.lnTwo.lo:ℝ) ≤ (Bounds.lnTwo.lo:ℝ) := by exact_mod_cast hc.1
  have hu : (Bounds.lnTwo.hi:ℝ) ≤ (t.lnTwo.hi:ℝ) := by exact_mod_cast hc.2.1
  exact ⟨hl.trans lnTwo_encloses.1,lnTwo_encloses.2.trans hu⟩

theorem unit_div64 (m : ℤ) :
    (↑(m*unit/64:ℤ):ℝ)/unit = (m:ℝ)/64 := by
  have hu : unit = (1562500000000000000:ℤ)*64 := by decide
  have he : m*unit/64 = m*1562500000000000000 := by
    rw [hu,←mul_assoc,Int.mul_ediv_cancel _ (by decide : (64:ℤ) ≠ 0)]
  rw [he,hu]
  push_cast
  ring

theorem fastTrans_logAnchor_sound {t : FastTrans} (h : t.check = true) {k : ℕ} (hk : k < 64) :
    Encloses (t.logTable.lookup k) (Real.log ((64+(k:ℝ))/64)) := by
  have ht : t.logTable.check (fun i => Bounds.logPoint Bounds.lnTwo ((64+(i:ℤ))*unit/64))
      6 0 1 = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have hp : 0 < (64+(k:ℤ))*unit/64 := by
    apply lt_of_lt_of_le (b := 1) (by decide)
    apply (Int.le_ediv_iff_mul_le (by decide : (64:ℤ)>0)).2
    have h : (0:ℤ) ≤ k := by positivity
    have h' : 1 ≤ unit := by decide
    nlinarith only [h,h',mul_nonneg h unit_pos_int.le]
  have H := logPoint_encloses lnTwo_encloses hp
  rw [unit_div64] at H
  push_cast at H
  have hr : Encloses
      (Bounds.logPoint Bounds.lnTwo ((64+((0+1*k:ℕ):ℤ))*unit/64))
      (Real.log ((64+((0+1*k:ℕ):ℝ))/64)) := by simpa using H
  simpa using smallTable_encloses (f := fun i => Real.log ((64+(i:ℝ))/64)) ht
    (show k < 2^6 from hk) hr

end OddZetaFour.G46.Analysis
