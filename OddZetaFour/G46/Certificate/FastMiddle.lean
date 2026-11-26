import Lean

/-!
Integer checker for fixed-fold witnesses in the G46 middle band.
All positions are scaled by a common positive denominator. Coincident
folded walls are deduplicated. Tail sites in each shell are counted as
one arithmetic progression, and the two parity classes of derivative
orders contribute only their extremal orders.
-/

namespace OddZetaFour.G46.Certificate

structure MiddleRow where
  leftNum : Nat
  leftDen : Nat
  rightNum : Nat
  rightDen : Nat
  fold : Option Nat
  upperNum : Nat
  upperDen : Nat
  deriving Repr

private def radii : List (Nat × Int) :=
  [(16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (21, 1), (23, 4)]

private def zeros : List (Nat × Nat) :=
  [(31, 41), (31, 42), (31, 43), (30, 44), (29, 45)]

/-- Endpoint coefficients of the count in the five paired zero blocks. -/
private def zeroEndpoints : List (Nat × Int) :=
  [(29, -1), (30, -1), (31, -3), (41, 1), (42, 1), (43, 1), (44, 1), (45, 1)]

private structure Wall where
  point : Nat
  poleJump : Int
  zeroJump : Int

private def insertWall (x : Wall) : List Wall → List Wall
  | [] => [x]
  | y :: ys =>
    if x.point < y.point then x :: y :: ys
    else if x.point = y.point then
      ⟨y.point, x.poleJump + y.poleJump, x.zeroJump + y.zeroJump⟩ :: ys
    else y :: insertWall x ys

private structure SweepStart where
  poles : Int
  roots : Int
  walls : List Wall

/--
An endpoint with remainder r contributes a jump −1 at r if r < p/2
and a jump +1 at p−r if r > p/2. The entire endpoint table is kept,
including walls whose coincident signed jumps cancel.
-/
private def pushEndpoint (p d : Nat) (s : SweepStart) (e : Nat) (poles roots : Int) : SweepStart :=
  let x := e * d
  let q := x / p
  let r := x % p
  let mirror := p - r
  let sign : Int := if r < mirror then -1 else if mirror < r then 1 else 0
  let poleBase := poles * (2 * (q : Int) + 1)
  let zeroBase := roots * (2 * (q : Int))
  let event : Wall := ⟨min r mirror, poles * sign, roots * sign⟩
  ⟨s.poles + poleBase, s.roots + zeroBase, insertWall event s.walls⟩

private def sweepStart (p d : Nat) : SweepStart :=
  let init : SweepStart := ⟨0, 0, [⟨0, 0, 0⟩, ⟨p / 2, 0, 0⟩]⟩
  let poles := radii.foldl (fun s (r, m) => pushEndpoint p d s r m 0) init
  zeroEndpoints.foldl (fun s (e, z) => pushEndpoint p d s e 0 z) poles

/-- The pre-normalization count for the pole/zero blocks at the scaled midpoint. -/
private def baseScore (p d : Nat) : Int :=
  let poles := radii.foldl (fun s (r, m) => s + m * (((2 * r * d) / p : Nat) : Int)) 0
  let roots := zeros.foldl (fun s (a, b) => s + ((b - a) * d) / p) 0
  poles - 2 * (roots : Int)

/-- A sparse descending histogram stores pairs of cost and multiplicity. -/
private abbrev Bins := List (Nat × Nat)

private def insertBin (value amount : Nat) : Bins → Bins
  | [] => [(value, amount)]
  | (cost, count) :: xs =>
    if cost < value then (value, amount) :: (cost, count) :: xs
    else if cost = value then (cost, count + amount) :: xs
    else (cost, count) :: insertBin value amount xs

private def bump (bins : Bins) (value amount : Nat) : Bins :=
  if value = 0 || amount = 0 then bins else insertBin value amount bins

/-- Every occupied site of a strip contributes the same initial cost. -/
private def addStrip (q : Option Nat) (bins : Bins) (width quantity cost : Nat) : Bins :=
  if cost = 0 then bins
  else
    match q with
    | none => bump bins cost (width * quantity)
    | some q =>
      let unchanged := min quantity (q + 1)
      let discounted := min (quantity - unchanged) ((cost - 1) / 2)
      (List.range discounted).foldl
        (fun acc i => bump acc (cost - 2 * (i + 1)) width)
        (bump bins cost (width * unchanged))

private def sweep (q : Option Nat) (poles cost : Int) (bins : Bins) : List Wall → Bins
  | l :: r :: rest =>
    let poles := poles + l.poleJump
    let cost := cost + l.poleJump - l.zeroJump
    let bins := addStrip q bins (r.point - l.point) poles.toNat cost.toNat
    sweep q poles cost bins (r :: rest)
  | _ => bins

private def maxCost (capacity : Nat) : Bins → Nat
  | [] => 0
  | (value, quantity) :: xs =>
    let used := min capacity quantity
    used * value + (if used = capacity then 0 else maxCost (capacity - used) xs)

/-- Numerator over 70 * d * 46 for the scaled midpoint p / d in the middle band. -/
def fastMiddleNumerator (p d : Nat) (q : Option Nat) : Nat :=
  let start := sweepStart p d
  let cost := 4 + start.poles - start.roots - baseScore p d
  let bins := sweep q start.poles cost [] start.walls
  let h := 70 * d
  let charge :=
    match q with
    | none => 0
    | some q =>
      let kmax := (2 * h) / p
      ((kmax - q) * (4 * h - p * (kmax + q + 1))) / 2
  charge + maxCost h bins

def rowWidthNum (r : MiddleRow) : Nat :=
  r.rightNum * r.leftDen - r.leftNum * r.rightDen

def rowWidthDen (r : MiddleRow) : Nat :=
  r.leftDen * r.rightDen

def rowP (r : MiddleRow) : Nat :=
  4 * (r.leftNum * r.rightDen + r.rightNum * r.leftDen)

def rowD (r : MiddleRow) : Nat :=
  8 * rowWidthDen r

/-- The last comparison cross-multiplies the exact claimed rational upper bound. -/
def fastMiddleRow (r : MiddleRow) : Bool :=
  let p := rowP r
  let d := rowD r
  decide (0 < r.leftDen ∧ 0 < r.rightDen ∧ 0 < r.upperDen ∧ 0 < rowWidthNum r ∧ 0 < p ∧
    p ≤ 25 * d ∧ r.fold.getD 0 ≤ (140 * d) / p ∧
    rowWidthNum r * fastMiddleNumerator p d r.fold * r.upperDen ≤
      r.upperNum * rowWidthDen r * (3220 * d))

def checkFastMiddle : List MiddleRow → Bool
  | [] => true
  | r :: rs => fastMiddleRow r && checkFastMiddle rs

theorem fastMiddleRow_bound {r : MiddleRow} (ok : fastMiddleRow r = true) :
    rowWidthNum r * fastMiddleNumerator (rowP r) (rowD r) r.fold * r.upperDen ≤
      r.upperNum * rowWidthDen r * (3220 * rowD r) := by
  exact (of_decide_eq_true ok).2.2.2.2.2.2.2

theorem checkedFastMiddle_row {rows : List MiddleRow} (ok : checkFastMiddle rows = true)
    {r : MiddleRow} (mem : r ∈ rows) : fastMiddleRow r = true := by
  induction rows with
  | nil => simp at mem
  | cons s ss ih =>
    simp only [checkFastMiddle, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with equal | rest
    · simpa only [equal] using ok.1
    · exact ih ok.2 rest

end OddZetaFour.G46.Certificate




