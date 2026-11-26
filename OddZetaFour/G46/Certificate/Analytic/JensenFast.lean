import OddZetaFour.G46.Certificate.Analytic.JensenInt
import OddZetaFour.G46.Certificate.Analytic.FastLog

namespace OddZetaFour.G46.Certificate.Analytic

def checkFastJensenRow (cs : List IntCircle) (i : Nat) (lower : Int) : Bool :=
  match intEnergyRowWith fastLogLo cs i with
  | none => false
  | some actual => decide (lower ≤ actual)

def checkFastJensenRows (cs : List IntCircle) : Nat → List Int → Bool
  | _, [] => true
  | i, a :: as => checkFastJensenRow cs i a && checkFastJensenRows cs (i+1) as

theorem checkFastJensenRows_append (cs : List IntCircle) (a b : List Int) (i : Nat) :
    checkFastJensenRows cs i (a ++ b) =
      (checkFastJensenRows cs i a && checkFastJensenRows cs (i+a.length) b) := by
  induction a generalizing i with
  | nil => simp [checkFastJensenRows]
  | cons a as ih =>
    simp [checkFastJensenRows, ih, Nat.add_comm, Nat.add_left_comm, Bool.and_assoc]

end OddZetaFour.G46.Certificate.Analytic
