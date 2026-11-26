import OddZetaFour.G46.Certificate.Analytic.JensenFast
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Sum the individually rounded Jensen checks using exact integer bounds and
the symmetry of the distance table. -/

namespace OddZetaFour.G46.Analysis

open Certificate.Analytic
open private rowNumerator from OddZetaFour.G46.Certificate.Analytic.JensenInt

def jensenPair (a b : IntCircle) : ℤ :=
  a.mass*b.mass*(fastLogLo (100*clippedDistanceSq a b false)+
    fastLogLo (100*clippedDistanceSq a b true))

def jensenNumerator (s t : List IntCircle) : ℤ :=
  (s.map fun a => (t.map (jensenPair a)).sum).sum

def jensenDenominator : ℤ := 4*massScale*massScale

theorem jensenDenominator_pos : 0 < jensenDenominator := by
  norm_num [jensenDenominator,massScale]

private theorem clippedDistanceSq_comm (a b : IntCircle) (r : Bool) :
    clippedDistanceSq a b r = clippedDistanceSq b a r := by
  cases r <;> simp only [clippedDistanceSq,Bool.false_eq_true,ite_true,ite_false]
  all_goals
    have he₁ : (a.x-b.x)*(a.x-b.x) = (b.x-a.x)*(b.x-a.x) := by ring
    rw [he₁,max_assoc]
    rw [max_assoc]
    try rw [show (a.y-b.y)*(a.y-b.y) = (b.y-a.y)*(b.y-a.y) by ring]
    try rw [show (a.y+b.y)*(a.y+b.y) = (b.y+a.y)*(b.y+a.y) by ring]
    rw [max_comm (a.radius*a.radius)]

theorem jensenPair_comm (a b : IntCircle) : jensenPair a b = jensenPair b a := by
  unfold jensenPair
  rw [clippedDistanceSq_comm a b false,clippedDistanceSq_comm a b true,mul_comm a.mass b.mass]

private theorem rowNumerator_eq (a b : IntCircle) (diagonal : Bool) :
    rowNumerator fastLogLo a b diagonal = (if diagonal then 1 else 2)*jensenPair a b := by
  unfold rowNumerator jensenPair
  ring

private theorem row_fold (a : IntCircle) (s : List IntCircle) (b : ℤ) :
    (s.foldl (fun t c => t+rowNumerator fastLogLo a c false) b) =
      b+2*(s.map (jensenPair a)).sum := by
  induction s generalizing b with
  | nil => simp
  | cons c s ih =>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons,rowNumerator_eq]
    simp only [Bool.false_eq_true,ite_false]
    ring

private theorem intEnergyRowWith_eq (pre : List IntCircle) (a : IntCircle) (rest : List IntCircle) :
    intEnergyRowWith fastLogLo (pre++a::rest) pre.length =
      some ((jensenPair a a+2*(pre.map (jensenPair a)).sum)/jensenDenominator) := by
  unfold intEnergyRowWith
  rw [List.getElem?_append_right (by omega),Nat.sub_self,List.getElem?_cons_zero]
  have h : (pre++a::rest).take pre.length = pre := by simp
  change some (((pre++a::rest).take pre.length).foldl
    (fun s b => s+rowNumerator fastLogLo a b false)
      (rowNumerator fastLogLo a a true)/(4*massScale*massScale)) = _
  rw [h,row_fold,rowNumerator_eq]
  simp [jensenDenominator]

private theorem jensen_cross_append (s t u : List IntCircle) :
    jensenNumerator s (t++u) = jensenNumerator s t + jensenNumerator s u := by
  induction s with
  | nil => simp [jensenNumerator]
  | cons a s ih =>
    simp only [jensenNumerator,List.map_cons,List.sum_cons,List.map_append,List.sum_append] at *
    linarith only [ih]

private theorem jensen_sum_checked (pre s : List IntCircle) (b : List ℤ)
    (hlen : b.length = s.length)
    (hh : checkFastJensenRows (pre++s) pre.length b = true) :
    b.sum*jensenDenominator ≤ jensenNumerator s s+2*jensenNumerator s pre := by
  induction b generalizing pre s with
  | nil =>
    have h : s = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen.symm)
    subst s
    simp [jensenNumerator]
  | cons v b ih =>
    cases s with
    | nil => simp at hlen
    | cons a s =>
      obtain ⟨hr,hrest⟩ := Bool.and_eq_true_iff.mp (show
        (checkFastJensenRow (pre++a::s) pre.length v &&
          checkFastJensenRows (pre++a::s) (pre.length+1) b) = true from hh)
      unfold checkFastJensenRow at hr
      rw [intEnergyRowWith_eq] at hr
      let num := jensenPair a a+2*(pre.map (jensenPair a)).sum
      have hv : v ≤ num/jensenDenominator := of_decide_eq_true hr
      have hv' : v*jensenDenominator ≤ num :=
        (mul_le_mul_of_nonneg_right hv jensenDenominator_pos.le).trans
          (Int.ediv_mul_le num jensenDenominator_pos.ne')
      have hrs : checkFastJensenRows ((pre++[a])++s) (pre++[a]).length b = true := by
        simpa [List.append_assoc] using hrest
      have H := ih (pre++[a]) s (by simpa using hlen) hrs
      have hsym : (s.map (jensenPair a)).sum = (s.map (fun c => jensenPair c a)).sum := by
        rw [show jensenPair a = (fun c => jensenPair c a) from funext (jensenPair_comm a)]
      rw [jensen_cross_append] at H
      simp [jensenNumerator] at H ⊢
      rw [hsym]
      dsimp [num] at hv'
      linarith only [hv',H]

theorem checkFastJensenRows_sum {cs : List IntCircle} {ls : List ℤ}
    (hlen : ls.length = cs.length) (hh : checkFastJensenRows cs 0 ls = true) :
    ls.sum*jensenDenominator ≤ jensenNumerator cs cs := by
  have H := jensen_sum_checked [] cs ls hlen hh
  have he : jensenNumerator cs [] = 0 := by
    induction cs with
    | nil => rfl
    | cons a cs ih => simp [jensenNumerator] at ih ⊢
  simpa [he] using H

end OddZetaFour.G46.Analysis
