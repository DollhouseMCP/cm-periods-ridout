import CmPeriodsRidout.LatticeJ
import CmPeriodsRidout.CurvePeriods

/-!
# Part A. Algebraic rescaling at fixed j

No existence result for lattices is used here. The two exceptional fibres
require just one root each. Elsewhere the ratio of the two weight factors
specifies the square of a common scale.
-/

noncomputable section
namespace CmPeriodsRidout.CurveBridge

open QuadraticPi EllipticInvariantScale EllipticLatticeScale EllipticLatticeTheta
  EllipticCMThetaScale

theorem invariantJ_eq_zero_iff {x y : ℂ} (hd : x ^ 3 - 27 * y ^ 2 ≠ 0) :
    invariantJ x y = 0 ↔ x = 0 := by
  norm_num [invariantJ, div_eq_zero_iff, hd]

theorem invariantJ_eq_1728_iff {x y : ℂ} (hd : x ^ 3 - 27 * y ^ 2 ≠ 0) :
    invariantJ x y = 1728 ↔ y = 0 := by
  rw [invariantJ, div_eq_iff hd]
  constructor
  · intro h
    have hsq : y ^ 2 = 0 := by linear_combination h / 46656
    exact sq_eq_zero_iff.mp hsq
  · rintro rfl
    ring

private theorem nonzero_root {z : ℂ} (hz : z ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ s : ℂ, s ≠ 0 ∧ s ^ n = z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq z hn
  refine ⟨s, ?_, hs⟩
  rintro rfl
  exact hz (hs.symm.trans (zero_pow hn.ne'))

private theorem common_scale {a b x y : ℂ}
    (hab : a ^ 3 - 27 * b ^ 2 ≠ 0) (hxy : x ^ 3 - 27 * y ^ 2 ≠ 0)
    (hj : invariantJ a b = invariantJ x y) :
    ∃ s : ℂ, s ≠ 0 ∧ a = x * s ^ 4 ∧ b = y * s ^ 6 := by
  have ha : a = 0 ↔ x = 0 := by
    rw [← invariantJ_eq_zero_iff hab, ← invariantJ_eq_zero_iff hxy, hj]
  have hb : b = 0 ↔ y = 0 := by
    rw [← invariantJ_eq_1728_iff hab, ← invariantJ_eq_1728_iff hxy, hj]
  by_cases hx : x = 0
  · -- j = 0. Only the weight-six invariant survives.
    have hy : y ≠ 0 := by intro h; simp [hx, h] at hxy
    obtain ⟨s, hs, hs6⟩ := nonzero_root (div_ne_zero (hb.not.mpr hy) hy) (by decide : 0 < 6)
    exact ⟨s, hs, by rw [ha.mpr hx, hx, zero_mul], by rw [hs6, mul_div_cancel₀ _ hy]⟩
  by_cases hy : y = 0
  · -- j = 1728. Only the weight-four invariant survives.
    obtain ⟨s, hs, hs4⟩ := nonzero_root (div_ne_zero (ha.not.mpr hx) hx) (by decide : 0 < 4)
    exact ⟨s, hs, by rw [hs4, mul_div_cancel₀ _ hx], by rw [hb.mpr hy, hy, zero_mul]⟩
  -- Generic fibre. One square root suffices for both weights.
  let A := a / x
  let B := b / y
  have hA : A ≠ 0 := div_ne_zero (ha.not.mpr hx) hx
  have hB : B ≠ 0 := div_ne_zero (hb.not.mpr hy) hy
  have hBA : B ^ 2 = A ^ 3 := by
    rw [invariantJ, invariantJ, div_eq_div_iff hab hxy] at hj
    dsimp only [A, B]
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero 2 hy) (pow_ne_zero 3 hx)]
    linear_combination hj / 46656
  obtain ⟨s, hs, hs2⟩ := nonzero_root (div_ne_zero hB hA) (by decide : 0 < 2)
  have hs4 : s ^ 4 = A := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hs2, div_pow, hBA]
    field_simp
  have hs6 : s ^ 6 = B := by
    rw [show 6 = 4 + 2 from rfl, pow_add, hs4, hs2, mul_div_cancel₀ _ hA]
  exact ⟨s, hs, by rw [hs4]; exact (mul_div_cancel₀ _ hx).symm,
    by rw [hs6]; exact (mul_div_cancel₀ _ hy).symm⟩

/-- Rescale an oriented pair to any nonsingular target with the same j. -/
theorem rescale_of_eq_j (L : PeriodPair) (hL : 0 < (ratio L).im)
    (hd : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0) (g₂ g₃ : ℂ)
    (hg : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) (hj : latticeJ L = invariantJ g₂ g₃) :
    ∃ (s : ℂ) (hs : s ≠ 0), 0 < (ratio (scale L s hs)).im ∧
      (scale L s hs).g₂ = g₂ ∧ (scale L s hs).g₃ = g₃ := by
  obtain ⟨s, hs, h4, h6⟩ := common_scale hd hg hj
  exact ⟨s, hs, by rwa [ratio_scale], (g2_scale_eq_iff L s hs g₂).mpr h4,
    (g3_scale_eq_iff L s hs g₃).mpr h6⟩

/-- Apply rescaling to the short model and transport normalization to E. -/
theorem rescale_to_curve (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (L : PeriodPair) (hL : 0 < (ratio L).im) (hd : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0)
    (hj : latticeJ L = invariantJ (-4 * ((E.toShortNF • E).a₄ : ℂ))
      (-4 * ((E.toShortNF • E).a₆ : ℂ))) :
    ∃ (s : ℂ) (hs : s ≠ 0), 0 < (ratio (scale L s hs)).im ∧
      (scale L s hs).g₂ = -4 * ((E.toShortNF • E).a₄ : ℂ) ∧
      (scale L s hs).g₃ = -4 * ((E.toShortNF • E).a₆ : ℂ) ∧
      Normalized (E.map (algebraMap ℚ ℂ)) (scale L s hs) := by
  let x : ℂ := (E.toShortNF • E).a₄
  let y : ℂ := (E.toShortNF • E).a₆
  have h : 4 * x ^ 3 + 27 * y ^ 2 ≠ 0 := by
    dsimp only [x, y]
    exact_mod_cast EllipticCMPaperNormalization.short_discriminant_ne_zero E
  have hg : (-4 * x) ^ 3 - 27 * (-4 * y) ^ 2 ≠ 0 := by
    rw [show (-4 * x) ^ 3 - 27 * (-4 * y) ^ 2 = -16 * (4 * x ^ 3 + 27 * y ^ 2) by ring]
    exact mul_ne_zero (by norm_num) h
  obtain ⟨s, hs, hp, h4, h6⟩ := rescale_of_eq_j L hL hd _ _ hg hj
  exact ⟨s, hs, hp, h4, h6, paper_normalized E h4 h6⟩

end CmPeriodsRidout.CurveBridge
