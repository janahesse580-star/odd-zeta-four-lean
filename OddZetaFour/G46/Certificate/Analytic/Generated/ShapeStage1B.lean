import OddZetaFour.G46.Certificate.Analytic.Generated.Data

namespace OddZetaFour.G46.Certificate.Analytic.Generated

theorem stage1bGeometryChecked : checkGeometry knots circles = true := by
  decide +kernel

theorem stage1bPartitionChecked : checkPanelPartition knots panels = true := by
  decide +kernel

end OddZetaFour.G46.Certificate.Analytic.Generated
