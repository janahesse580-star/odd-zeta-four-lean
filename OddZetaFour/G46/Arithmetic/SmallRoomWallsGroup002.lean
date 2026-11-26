import OddZetaFour.G46.Arithmetic.SmallRoomWalls
import OddZetaFour.G46.Certificate.Generated.ArithmeticSmall002

namespace OddZetaFour.G46.Arithmetic

open Certificate

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small032_frequency_checked :
    small032.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small033_frequency_checked :
    small033.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small034_frequency_checked :
    small034.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small035_frequency_checked :
    small035.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small036_frequency_checked :
    small036.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small037_frequency_checked :
    small037.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small038_frequency_checked :
    small038.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small039_frequency_checked :
    small039.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small040_frequency_checked :
    small040.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small041_frequency_checked :
    small041.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small042_frequency_checked :
    small042.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small043_frequency_checked :
    small043.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small044_frequency_checked :
    small044.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small045_frequency_checked :
    small045.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small046_frequency_checked :
    small046.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small047_frequency_checked :
    small047.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

theorem smallGroup002_walls_checked :
    smallGroup002.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  simp only [smallGroup002, List.flatten_cons, List.flatten_nil, List.append_nil, List.all_append,
    small032_frequency_checked, small033_frequency_checked, small034_frequency_checked, small035_frequency_checked, small036_frequency_checked, small037_frequency_checked, small038_frequency_checked, small039_frequency_checked, small040_frequency_checked, small041_frequency_checked, small042_frequency_checked, small043_frequency_checked, small044_frequency_checked, small045_frequency_checked, small046_frequency_checked, small047_frequency_checked, Bool.and_true]

end OddZetaFour.G46.Arithmetic
