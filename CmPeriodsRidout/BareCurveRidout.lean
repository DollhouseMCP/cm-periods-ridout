import CmPeriodsRidout.EndomorphismScalar
import CmPeriodsRidout.GeometricAddition
import CmPeriodsRidout.BareCurveMatchingPair
import CmPeriodsRidout.ModularRebasis

/-!
# From a complex curve endomorphism to arithmetic of real periods

Both the analytic and the group conditions are intrinsic to the given
complex equation. The integer test uses Mathlib's geometric group, before
the construction of a matching pair.
-/

noncomputable section
namespace CmPeriodsRidout.CurveBridge

open QuadraticPi EllipticCMAction EllipticLatticeScale FinitePrimes

section

variable {W : WeierstrassCurve ℂ} [W.IsElliptic] {L : PeriodPair}

/-- An endomorphism of the pointed complex curve with its geometric addition. -/
def CurveEndomorphism (φ : Curve W → Curve W) : Prop :=
  φ (infinity W) = infinity W ∧ HolomorphicInCharts φ ∧
    ∀ p q, φ (geometricAdd p q) = geometricAdd (φ p) (φ q)

/-- Distinct from every integer multiplication, witnessed on curve points. -/
def Nonintegral (φ : Curve W → Curve W) : Prop :=
  ∀ n : ℤ, ∃ p : Curve W, φ p ≠ geometricMul n p

/-- Comparison with actual integer multiplication is separate from scalarity. -/
theorem noninteger_of_nonintegral (h : Normalized W L) {φ : Curve W → Curve W}
    (hφ : Nonintegral φ) {α : ℂ} (he : ∀ z, φ (project h z) = project h (α * z)) :
    ∀ n : ℤ, α ≠ (n : ℂ) := by
  intro n hn
  obtain ⟨p, hp⟩ := hφ n
  obtain ⟨z, rfl⟩ := project_surjective h p
  exact hp (by rw [he, hn, project_geometricMul])

theorem CurveEndomorphism.noninteger_scalar {φ : Curve W → Curve W}
    (hφ : CurveEndomorphism φ) (hne : Nonintegral φ) (h : Normalized W L) :
    ∃ α : ℂ, PreservesLattice L α ∧ (∀ n : ℤ, α ≠ (n : ℂ)) ∧
      ∀ z, φ (project h z) = project h (α * z) := by
  obtain ⟨α, ha, he⟩ := scalar_of_holomorphic h hφ.2.1 hφ.1
  exact ⟨α, ha, noninteger_of_nonintegral h hne he, he⟩

/-- Construct an endomorphism from a proved action on a specific lattice.
This converse is useful for examples and is independent of the period bounds. -/
theorem scalarMap_endomorphism (h : Normalized W L) {α : ℂ} (ha : PreservesLattice L α) :
    CurveEndomorphism (scalarMap h α) := by
  have he := scalarMap_project h ha
  refine ⟨?_, holomorphic_of_intertwining h he, ?_⟩
  · simpa only [mul_zero, project_mem h (zero_mem _)] using he 0
  · intro p q
    obtain ⟨z, rfl⟩ := project_surjective h p
    obtain ⟨w, rfl⟩ := project_surjective h q
    rw [← project_geometricAdd, he, he, he, mul_add, project_geometricAdd]

/-- A half-period supplies a concrete point separating a noninteger
multiplier from each geometric integer multiplication. -/
theorem scalarMap_nonintegral (h : Normalized W L) {α : ℂ} (ha : PreservesLattice L α)
    (hne : ∀ n : ℤ, α ≠ (n : ℂ)) : Nonintegral (scalarMap h α) := by
  intro n
  let z := (L.ω₁ / 2) / ((n : ℂ) - α)
  refine ⟨project h z, ?_⟩
  rw [scalarMap_project h ha, ← project_geometricMul, Ne, project_eq_iff, ← sub_mul,
    show ((n : ℂ) - α) * z = L.ω₁ / 2 from mul_div_cancel₀ _ (sub_ne_zero.mpr (hne n).symm)]
  exact L.ω₁_div_two_notMem_lattice

end

/-- Cycle Ridout bounds with no period pair, multiplier or theta input. -/
theorem paper_cycle_ridout_of_bare_curve (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (φ : Curve (E.map (algebraMap ℚ ℂ)) → Curve (E.map (algebraMap ℚ ℂ)))
    (hφ : CurveEndomorphism φ) (hne : Nonintegral φ)
    (r : ℚ) (hr : r ≠ 0) (x : ℝ) (hx : x ≠ 0)
    (γ : C(ℝ, Curve (E.map (algebraMap ℚ ℂ)))) (hc : γ 0 = γ 1) (ha : Admissible γ 0 1)
    (hi : scaledIntegral (r : ℂ) γ = x) :
    ReducedRidoutBound x ∧ RidoutBound x ∧ SUnitRidoutBound x ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound x b ∧ fixedBaseExponent x b = 1) := by
  obtain ⟨L, hL, h₂, h₃, h⟩ := exists_matching_pair_normalized E
  obtain ⟨α, hα, hn, _⟩ := hφ.noninteger_scalar hne h
  exact paper_cycle_ridout_of_matching_pair E L hL h₂ h₃ α hα hn r hr x hx γ hc ha hi

/-- The ordinary exponent for a real member of the scaled curve periods.
Here periods are defined by integrals of closed admissible cycles. -/
theorem paper_period_main_of_bare_curve (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (φ : Curve (E.map (algebraMap ℚ ℂ)) → Curve (E.map (algebraMap ℚ ℂ)))
    (hφ : CurveEndomorphism φ) (hne : Nonintegral φ)
    (r : ℚ) (hr : r ≠ 0) (x : ℝ) (hx : x ≠ 0)
    (hp : (x : ℂ) ∈ (fun d => (r : ℂ) * d) '' periods (E.map (algebraMap ℚ ℂ))) :
    Irrational x ∧ irrationalityExponent x = 2 ∧ EventualLowerBound x := by
  obtain ⟨L, hL, h₂, h₃, h⟩ := exists_matching_pair_normalized E
  obtain ⟨α, hα, hn, _⟩ := hφ.noninteger_scalar hne h
  apply paper_period_main_of_matching_pair E L hL h₂ h₃ α hα hn r hr x hx
  rw [periods_eq_lattice h] at hp
  obtain ⟨d, hd, he⟩ := hp
  exact (mem_scale_lattice _ _ _ _).mpr ⟨d, hd, he.symm⟩

/-- The same ordinary conclusion in the explicit cycle interface. -/
theorem paper_cycle_main_of_bare_curve (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (φ : Curve (E.map (algebraMap ℚ ℂ)) → Curve (E.map (algebraMap ℚ ℂ)))
    (hφ : CurveEndomorphism φ) (hne : Nonintegral φ)
    (r : ℚ) (hr : r ≠ 0) (x : ℝ) (hx : x ≠ 0)
    (γ : C(ℝ, Curve (E.map (algebraMap ℚ ℂ)))) (hc : γ 0 = γ 1) (ha : Admissible γ 0 1)
    (hi : scaledIntegral (r : ℂ) γ = x) :
    Irrational x ∧ irrationalityExponent x = 2 ∧ EventualLowerBound x := by
  apply paper_period_main_of_bare_curve E φ hφ hne r hr x hx
  have he : scaledIntegral (r : ℂ) γ = (r : ℂ) * integral γ :=
    intervalIntegral.integral_const_mul _ _
  exact ⟨integral γ, ⟨γ, hc, ha, rfl⟩, he.symm.trans hi⟩

namespace SqrtTwo

attribute [local instance] elliptic

/-- Multiplication by i√2 descended from the proved full rectangular lattice
of y² = x³ − 4x² + 2x. -/
def sqrtNegTwo : Curve W → Curve W := scalarMap normalized Rectangle.tau

theorem sqrtNegTwo_project (z : ℂ) :
    sqrtNegTwo (project normalized z) = project normalized (Rectangle.tau * z) :=
  scalarMap_project normalized cm_action z

theorem sqrtNegTwo_endomorphism : CurveEndomorphism sqrtNegTwo :=
  scalarMap_endomorphism normalized cm_action

theorem sqrtNegTwo_nonintegral : Nonintegral sqrtNegTwo :=
  scalarMap_nonintegral normalized cm_action noninteger

/-- Check the quadratic relation pointwise in the actual geometric group. -/
theorem sqrtNegTwo_square (p : Curve W) :
    sqrtNegTwo (sqrtNegTwo p) = geometricMul (-2) p := by
  obtain ⟨z, rfl⟩ := project_surjective normalized p
  rw [sqrtNegTwo_project, sqrtNegTwo_project, ← mul_assoc, ← sq, Rectangle.tau_sq,
    ← project_geometricMul]
  norm_num

theorem R_ridout_of_bare_curve :
    ReducedRidoutBound R ∧ RidoutBound R ∧ SUnitRidoutBound R ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound R b ∧ fixedBaseExponent R b = 1) := by
  refine paper_cycle_ridout_of_bare_curve E sqrtNegTwo sqrtNegTwo_endomorphism
    sqrtNegTwo_nonintegral 1 one_ne_zero R R_pos.ne' loop loop_closed loop_admissible ?_
  simpa only [scaledIntegral, Rat.cast_one, one_mul, integral] using loop_integral

theorem R_main_of_bare_curve :
    Irrational R ∧ irrationalityExponent R = 2 ∧ EventualLowerBound R := by
  refine paper_cycle_main_of_bare_curve E sqrtNegTwo sqrtNegTwo_endomorphism
    sqrtNegTwo_nonintegral 1 one_ne_zero R R_pos.ne' loop loop_closed loop_admissible ?_
  simpa only [scaledIntegral, Rat.cast_one, one_mul, integral] using loop_integral

end SqrtTwo
end CmPeriodsRidout.CurveBridge
