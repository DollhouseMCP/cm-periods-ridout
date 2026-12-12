import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

/-! # The common invariant for lattice surjectivity and algebraic rescaling -/

noncomputable section
namespace CmPeriodsRidout.CurveBridge

/-- The classical j-invariant in the convention y² = 4x³ − g₂x − g₃.
The applications below require nonzero discriminant. -/
def invariantJ (g₂ g₃ : ℂ) : ℂ :=
  1728 * g₂ ^ 3 / (g₂ ^ 3 - 27 * g₃ ^ 2)

/-- The j-invariant computed from the two Weierstrass lattice sums. -/
def latticeJ (L : PeriodPair) : ℂ := invariantJ L.g₂ L.g₃

end CmPeriodsRidout.CurveBridge
