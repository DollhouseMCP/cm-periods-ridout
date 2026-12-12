import CmPeriodsRidout.InvariantRescaling
import CmPeriodsRidout.LatticeJSurjectivity

/-! # Matching periods for a rational Weierstrass equation -/

noncomputable section
namespace CmPeriodsRidout.CurveBridge

open QuadraticPi.EllipticLatticeScale QuadraticPi.EllipticLatticeTheta

/-- A single oriented pair matches the short model and is normalized for
the original complex equation. No lattice or CM action is supplied. -/
theorem exists_matching_pair_normalized (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ L : PeriodPair, 0 < (ratio L).im ∧
      L.g₂ = -4 * ((E.toShortNF • E).a₄ : ℂ) ∧
      L.g₃ = -4 * ((E.toShortNF • E).a₆ : ℂ) ∧
      Normalized (E.map (algebraMap ℚ ℂ)) L := by
  obtain ⟨L, hL, hd, hj⟩ := exists_lattice_j
    (invariantJ (-4 * ((E.toShortNF • E).a₄ : ℂ)) (-4 * ((E.toShortNF • E).a₆ : ℂ)))
  obtain ⟨s, hs, h⟩ := rescale_to_curve E L hL hd hj
  exact ⟨scale L s hs, h⟩

/-- Bare-curve existence in the two-invariant interface. -/
theorem exists_matching_pair (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ L : PeriodPair, 0 < (ratio L).im ∧
      L.g₂ = -4 * ((E.toShortNF • E).a₄ : ℂ) ∧
      L.g₃ = -4 * ((E.toShortNF • E).a₆ : ℂ) := by
  obtain ⟨L, hL, h4, h6, _⟩ := exists_matching_pair_normalized E
  exact ⟨L, hL, h4, h6⟩

end CmPeriodsRidout.CurveBridge
