import OddZetaFour.G46.Arithmetic.SmallRoomWalls
import OddZetaFour.G46.Certificate.Generated.ArithmeticSmall004

namespace OddZetaFour.G46.Arithmetic

open Certificate

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small064_frequency_checked :
    small064.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small065_frequency_checked :
    small065.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small066_frequency_checked :
    small066.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

theorem smallGroup004_walls_checked :
    smallGroup004.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  simp only [smallGroup004, List.flatten_cons, List.flatten_nil, List.append_nil, List.all_append,
    small064_frequency_checked, small065_frequency_checked, small066_frequency_checked, Bool.and_true]

end OddZetaFour.G46.Arithmetic
