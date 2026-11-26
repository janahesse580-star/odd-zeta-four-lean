import OddZetaFour.G46.Arithmetic.SmallRoomWalls
import OddZetaFour.G46.Certificate.Generated.ArithmeticSmall003

namespace OddZetaFour.G46.Arithmetic

open Certificate

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small048_frequency_checked :
    small048.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small049_frequency_checked :
    small049.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small050_frequency_checked :
    small050.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small051_frequency_checked :
    small051.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small052_frequency_checked :
    small052.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small053_frequency_checked :
    small053.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small054_frequency_checked :
    small054.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small055_frequency_checked :
    small055.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small056_frequency_checked :
    small056.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small057_frequency_checked :
    small057.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small058_frequency_checked :
    small058.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small059_frequency_checked :
    small059.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small060_frequency_checked :
    small060.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small061_frequency_checked :
    small061.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small062_frequency_checked :
    small062.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small063_frequency_checked :
    small063.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

theorem smallGroup003_walls_checked :
    smallGroup003.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  simp only [smallGroup003, List.flatten_cons, List.flatten_nil, List.append_nil, List.all_append,
    small048_frequency_checked, small049_frequency_checked, small050_frequency_checked, small051_frequency_checked, small052_frequency_checked, small053_frequency_checked, small054_frequency_checked, small055_frequency_checked, small056_frequency_checked, small057_frequency_checked, small058_frequency_checked, small059_frequency_checked, small060_frequency_checked, small061_frequency_checked, small062_frequency_checked, small063_frequency_checked, Bool.and_true]

end OddZetaFour.G46.Arithmetic
