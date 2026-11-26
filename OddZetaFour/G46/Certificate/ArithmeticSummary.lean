import OddZetaFour.G46.Certificate.FastMiddle
import OddZetaFour.G46.Certificate.ShortWindow

namespace OddZetaFour.G46.Certificate

/-- Structural endpoint equality is sufficient for the reduced frozen endpoints. -/
def samePoint (p q : Endpt) : Bool :=
  decide (p.num = q.num ∧ p.den = q.den)

private theorem samePoint_eq {p q : Endpt} (h : samePoint p q = true) : p = q := by
  cases p with
  | mk a b =>
    cases q with
    | mk c d =>
      simp [samePoint] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- Check consecutive strictly increasing rows, including both endpoint equalities. -/
def checkBandChain (left right : α → Endpt) (last : Endpt) (first : Endpt) :
    List α → Bool
  | [] => samePoint first last
  | r :: rs => samePoint first (left r) &&
      (validInterval (left r) (right r) && checkBandChain left right last (right r) rs)

theorem checkBandChain_append {left right : α → Endpt} {a b c : Endpt} {xs ys : List α}
    (hx : checkBandChain left right b a xs = true)
    (hy : checkBandChain left right c b ys = true) :
    checkBandChain left right c a (xs ++ ys) = true := by
  induction xs generalizing a with
  | nil =>
    have eq : a = b := samePoint_eq hx
    simpa [eq] using hy
  | cons x xs ih =>
    simp only [checkBandChain, Bool.and_eq_true, List.cons_append] at hx ⊢
    exact ⟨hx.1, hx.2.1, ih hx.2.2⟩

def middleLeft (r : MiddleRow) : Endpt := ⟨r.leftNum, r.leftDen⟩
def middleRight (r : MiddleRow) : Endpt := ⟨r.rightNum, r.rightDen⟩

theorem checkFastMiddle_append (xs ys : List MiddleRow) :
    checkFastMiddle (xs ++ ys) = (checkFastMiddle xs && checkFastMiddle ys) := by
  induction xs with
  | nil => simp [checkFastMiddle]
  | cons r rs ih => simp [checkFastMiddle, ih, Bool.and_assoc]

def smallUnits (rows : List SmallRow) : Nat := (rows.map SmallRow.upperUnits).sum

theorem smallUnits_append (xs ys : List SmallRow) :
    smallUnits (xs ++ ys) = smallUnits xs + smallUnits ys := by
  simp [smallUnits, List.sum_append]

def upperRat (num : Int) (den : Nat) : Rat := Rat.divInt num den

def middleUpper (r : MiddleRow) : Rat := upperRat r.upperNum r.upperDen
def shortUpper (r : ShortRow) : Rat := upperRat r.upperNum r.upperDen
def highUpper (r : HighRow) : Rat := upperRat r.upperNum r.upperDen
def factorialUpper (r : FactorialTailRow) : Rat := upperRat r.upperNum r.upperDen

def upperSum (upper : α → Rat) : List α → Rat
  | [] => 0
  | r :: rs => upper r + upperSum upper rs

theorem upperSum_append (upper : α → Rat) (xs ys : List α) :
    upperSum upper (xs ++ ys) = upperSum upper xs + upperSum upper ys := by
  induction xs with
  | nil => simp [upperSum, Rat.zero_add]
  | cons r rs ih => simp [upperSum, ih, Rat.add_assoc]

end OddZetaFour.G46.Certificate

