import OddZetaFour.G46.Arithmetic.SmallRoomWallsGroup000
import OddZetaFour.G46.Arithmetic.SmallRoomWallsGroup001
import OddZetaFour.G46.Arithmetic.SmallRoomWallsGroup002
import OddZetaFour.G46.Arithmetic.SmallRoomWallsGroup003
import OddZetaFour.G46.Arithmetic.SmallRoomWallsGroup004
import OddZetaFour.G46.Certificate.Generated.ArithmeticTotal

/-! The room wall checks for all frozen small-band rows. -/

namespace OddZetaFour.G46.Arithmetic

open Certificate

theorem smallBandRows_walls_checked :
    smallBandRows.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  simp only [smallBandRows, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.all_append, smallGroup000_walls_checked, smallGroup001_walls_checked,
    smallGroup002_walls_checked, smallGroup003_walls_checked, smallGroup004_walls_checked,
    Bool.and_true]

theorem smallRow_walls_checked (r : SmallRow) (hr : r ∈ smallBandRows) :
    checkSmallRoomWalls r.a r.b = true :=
  List.all_eq_true.mp smallBandRows_walls_checked r hr

end OddZetaFour.G46.Arithmetic
