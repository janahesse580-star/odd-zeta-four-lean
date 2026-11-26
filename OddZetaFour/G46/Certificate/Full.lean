import OddZetaFour.G46.Certificate.Generated.ArithmeticTotal
import OddZetaFour.G46.Certificate.Analytic.Stage1B.FullCertificate

namespace OddZetaFour.G46.Certificate

/-- The two exact finite certificate budgets sum to a strictly negative bound. -/
theorem finiteFrozenNetBound :
    (Analytic.Stage1B.analyticCap : Rat) / (Analytic.unit : Rat) + arithmeticBudget ≤
      (-62382775194 / 1000000000000 : Rat) := by
  rw [Analytic.Stage1B.analyticRateExact, arithmeticBudget_exact]
  decide +kernel

end OddZetaFour.G46.Certificate
