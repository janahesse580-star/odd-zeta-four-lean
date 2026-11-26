import OddZetaFour.G46.Analysis.AnalyticRate
import OddZetaFour.G46.Analysis.TailMonotonicity
import OddZetaFour.G46.Stage3A3Results

namespace OddZetaFour.G46

/-- At least one of the real values ζ(7), ζ(9), ζ(11), and ζ(13) is irrational. -/
theorem exists_irrational_riemannZeta_seven_to_thirteen :
    ∃ s ∈ ({7, 9, 11, 13} : Finset ℕ), Irrational ((riemannZeta (s:ℂ)).re) := by
  simpa only [FourZetaIrrational,fourWeights] using
    Stage3A.exists_irrational_riemannZeta_seven_to_thirteen_of_analytic_rate
      Analysis.eventually_abs_det_le

end OddZetaFour.G46
