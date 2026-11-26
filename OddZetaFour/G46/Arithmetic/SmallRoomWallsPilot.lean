import OddZetaFour.G46.Arithmetic.SmallRoomWalls
import OddZetaFour.G46.Certificate.Generated.Small000

namespace OddZetaFour.G46.Arithmetic

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem small000_frequency_checked :
    Certificate.small000.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

end OddZetaFour.G46.Arithmetic
