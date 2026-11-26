import OddZetaFour.G46.Arithmetic.SmallActualRoomProfiles
import OddZetaFour.G46.Arithmetic.SmallRoomWallsAll

/-! The actual small-prime band satisfies the frozen budget. -/

namespace OddZetaFour.G46.Arithmetic

theorem small_band_rate : IsBandRate 0 (11/20) smallBudget :=
  small_band_rate_of_room_profiles
    (smallAffineRoomProfiles_of_all_walls smallBandRows_walls_checked)

end OddZetaFour.G46.Arithmetic
