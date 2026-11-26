import OddZetaFour.G46.Arithmetic.SmallRoomWalls
import OddZetaFour.G46.Certificate.Generated.ArithmeticSmall001

namespace OddZetaFour.G46.Arithmetic

open Certificate

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small016_frequency_checked :
    small016.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small017_frequency_checked :
    small017.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small018_frequency_checked :
    small018.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small019_frequency_checked :
    small019.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small020_frequency_checked :
    small020.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small021_frequency_checked :
    small021.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small022_frequency_checked :
    small022.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small023_frequency_checked :
    small023.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small024_frequency_checked :
    small024.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small025_frequency_checked :
    small025.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small026_frequency_checked :
    small026.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small027_frequency_checked :
    small027.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small028_frequency_checked :
    small028.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small029_frequency_checked :
    small029.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small030_frequency_checked :
    small030.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem small031_frequency_checked :
    small031.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  decide +kernel

theorem smallGroup001_walls_checked :
    smallGroup001.all (fun r => checkSmallRoomWalls r.a r.b) = true := by
  simp only [smallGroup001, List.flatten_cons, List.flatten_nil, List.append_nil, List.all_append,
    small016_frequency_checked, small017_frequency_checked, small018_frequency_checked, small019_frequency_checked, small020_frequency_checked, small021_frequency_checked, small022_frequency_checked, small023_frequency_checked, small024_frequency_checked, small025_frequency_checked, small026_frequency_checked, small027_frequency_checked, small028_frequency_checked, small029_frequency_checked, small030_frequency_checked, small031_frequency_checked, Bool.and_true]

end OddZetaFour.G46.Arithmetic
