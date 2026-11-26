import OddZetaFour.G46.Certificate.Analytic.Generated.JensenFast000
import OddZetaFour.G46.Certificate.Analytic.Generated.JensenFast001
import OddZetaFour.G46.Certificate.Analytic.Generated.JensenFast002
import OddZetaFour.G46.Certificate.Analytic.Generated.JensenFast003
import OddZetaFour.G46.Certificate.Analytic.Generated.JensenFast004
import OddZetaFour.G46.Certificate.Analytic.Generated.JensenFast005
import OddZetaFour.G46.Certificate.Analytic.Generated.JensenFast006
import OddZetaFour.G46.Certificate.Analytic.Generated.JensenFast007
import OddZetaFour.G46.Certificate.Analytic.Generated.JensenFast008

namespace OddZetaFour.G46.Certificate.Analytic.Generated

private theorem jensenLowersCover :
    energyLowers = jensenFast000Lowers ++ (jensenFast001Lowers ++ (jensenFast002Lowers ++ (jensenFast003Lowers ++ (jensenFast004Lowers ++ (jensenFast005Lowers ++ (jensenFast006Lowers ++ (jensenFast007Lowers ++ (jensenFast008Lowers)))))))) := by
  rfl

private theorem jensenCheckedAppend (i : Nat) (a b : List Int)
    (h₁ : checkFastJensenRows intCircles i a = true)
    (h₂ : checkFastJensenRows intCircles (i+a.length) b = true) :
    checkFastJensenRows intCircles i (a ++ b) = true := by
  rewrite [checkFastJensenRows_append]
  exact Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩

/-- All rows follow from the separate shard proofs. -/
theorem allJensenRowsChecked : checkFastJensenRows intCircles 0 energyLowers = true := by
  rewrite [jensenLowersCover]

  have tail008 := jensenFast008Checked
  have tail007 := jensenCheckedAppend 58 jensenFast007Lowers
    (jensenFast008Lowers) jensenFast007Checked tail008
  have tail006 := jensenCheckedAppend 50 jensenFast006Lowers
    (jensenFast007Lowers ++ (jensenFast008Lowers)) jensenFast006Checked tail007
  have tail005 := jensenCheckedAppend 42 jensenFast005Lowers
    (jensenFast006Lowers ++ (jensenFast007Lowers ++ (jensenFast008Lowers))) jensenFast005Checked tail006
  have tail004 := jensenCheckedAppend 34 jensenFast004Lowers
    (jensenFast005Lowers ++ (jensenFast006Lowers ++ (jensenFast007Lowers ++ (jensenFast008Lowers)))) jensenFast004Checked tail005
  have tail003 := jensenCheckedAppend 26 jensenFast003Lowers
    (jensenFast004Lowers ++ (jensenFast005Lowers ++ (jensenFast006Lowers ++ (jensenFast007Lowers ++ (jensenFast008Lowers))))) jensenFast003Checked tail004
  have tail002 := jensenCheckedAppend 18 jensenFast002Lowers
    (jensenFast003Lowers ++ (jensenFast004Lowers ++ (jensenFast005Lowers ++ (jensenFast006Lowers ++ (jensenFast007Lowers ++ (jensenFast008Lowers)))))) jensenFast002Checked tail003
  have tail001 := jensenCheckedAppend 9 jensenFast001Lowers
    (jensenFast002Lowers ++ (jensenFast003Lowers ++ (jensenFast004Lowers ++ (jensenFast005Lowers ++ (jensenFast006Lowers ++ (jensenFast007Lowers ++ (jensenFast008Lowers))))))) jensenFast001Checked tail002
  have tail000 := jensenCheckedAppend 0 jensenFast000Lowers
    (jensenFast001Lowers ++ (jensenFast002Lowers ++ (jensenFast003Lowers ++ (jensenFast004Lowers ++ (jensenFast005Lowers ++ (jensenFast006Lowers ++ (jensenFast007Lowers ++ (jensenFast008Lowers)))))))) jensenFast000Checked tail001
  exact tail000

#print axioms allJensenRowsChecked

end OddZetaFour.G46.Certificate.Analytic.Generated
