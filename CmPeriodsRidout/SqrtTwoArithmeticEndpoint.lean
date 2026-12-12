import CmPeriodsRidout.CurvePeriods
import CmPeriodsRidout.SqrtTwoRationalPilot
import CmPeriodsRidout.ThetaSimplicity

/-!
# Arithmetic of the real period of y² = x³ − 4x² + 2x

For `R = 2 K(√2 − 1) / √(2 + √2)`, the Ridout bounds use the explicit
projective loop. The ordinary exponent uses the first lattice generator.
-/

namespace CmPeriodsRidout.CurveBridge.SqrtTwo

open QuadraticPi EllipticLatticeTheta FinitePrimes

private theorem theta_simple : deriv (multiplier (Rectangle.pair R_pos)) 0 ≠ 0 := by
  apply multiplier_simple_of_half_le
  change 1 / 2 ≤ (Rectangle.tau * (R : ℂ) / R).im
  rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr R_pos.ne')]
  simpa [Rectangle.tau] using Real.le_sqrt_of_sq_le (by norm_num : (1 / 2 : ℝ) ^ 2 ≤ 2)

attribute [local instance] elliptic

/-- Two-sided and S-unit Ridout bounds for the loop integral, with exponent one
for every fixed base at least two. -/
theorem R_ridout_unconditional :
    ReducedRidoutBound R ∧ RidoutBound R ∧ SUnitRidoutBound R ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound R b ∧ fixedBaseExponent R b = 1) := by
  refine paper_cycle_ridout E (Rectangle.pair R_pos) orientation paper_invariants.1
    paper_invariants.2 theta_simple Rectangle.tau (Rectangle.cm R_pos) noninteger
    (1 : ℚ) one_ne_zero R R_pos.ne' loop loop_closed loop_admissible ?_
  simpa only [scaledIntegral, Rat.cast_one, one_mul, integral] using loop_integral

/-- The ordinary irrationality exponent of the primitive real period is two. -/
theorem irrationalityExponent_R_eq_two : irrationalityExponent R = 2 := by
  refine (EllipticCMPaperNormalization.paper_period_main_of_noninteger_CM E
    (Rectangle.pair R_pos) orientation paper_invariants.1 paper_invariants.2 theta_simple
    Rectangle.tau (Rectangle.cm R_pos) noninteger (1 : ℚ) one_ne_zero R R_pos.ne' ?_).2.1
  exact (EllipticLatticeScale.mem_scale_lattice _ _ _ _).mpr
    ⟨R, (Rectangle.pair R_pos).ω₁_mem_lattice, by simp⟩

end CmPeriodsRidout.CurveBridge.SqrtTwo
