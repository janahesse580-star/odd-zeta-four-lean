import OddZetaFour.G46.Arithmetic.RoomWallOrder
import OddZetaFour.G46.Certificate.ArithmeticSummary
import OddZetaFour.G46.Certificate.Generated.Middle000

namespace OddZetaFour.G46.Arithmetic

open Certificate

def checkMiddleRoomWalls (r : MiddleRow) : Bool :=
  checkRoomFrequencies (middleLeft r) (middleRight r)

set_option maxHeartbeats 0 in
set_option maxRecDepth 24000 in
theorem middle000_walls_checked : middle000.all checkMiddleRoomWalls = true := by
  decide +kernel

end OddZetaFour.G46.Arithmetic

