import OddZetaFour.G46.Arithmetic.SmallRoomWalls
import OddZetaFour.G46.Arithmetic.SmallRoomWallsPilot
import OddZetaFour.G46.Certificate.Generated.ArithmeticSmall000

namespace OddZetaFour.G46.Arithmetic

open Certificate

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small001_frequency_checked :
    small001.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small002_frequency_checked :
    small002.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small003_frequency_checked :
    small003.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small004_frequency_checked :
    small004.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small005_frequency_checked :
    small005.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small006_frequency_checked :
    small006.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small007_frequency_checked :
    small007.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small008_frequency_checked :
    small008.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small009_frequency_checked :
    small009.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small010_frequency_checked :
    small010.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small011_frequency_checked :
    small011.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small012_frequency_checked :
    small012.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small013_frequency_checked :
    small013.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small014_frequency_checked :
    small014.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small015_frequency_checked :
    small015.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

theorem smallGroup000_walls_checked :
    smallGroup000.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  simp only [smallGroup000, List.flatten_cons, List.flatten_nil, List.append_nil, List.all_append,
    small000_frequency_checked, small001_frequency_checked, small002_frequency_checked, small003_frequency_checked, small004_frequency_checked, small005_frequency_checked, small006_frequency_checked, small007_frequency_checked, small008_frequency_checked, small009_frequency_checked, small010_frequency_checked, small011_frequency_checked, small012_frequency_checked, small013_frequency_checked, small014_frequency_checked, small015_frequency_checked, Bool.and_true]

end OddZetaFour.G46.Arithmetic
