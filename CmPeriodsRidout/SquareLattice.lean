import CmPeriodsRidout.Pilots
import CmPeriodsRidout.ThetaSimplicity
import QuadraticPi.LemniscateOmegaNormalization

noncomputable section
namespace CmPeriodsRidout

open Complex QuadraticPi EllipticLatticeTheta LemniscatePeriod
open EllipticCMAction FinitePrimes

private theorem omegaPair_ratio : ratio omegaPair = I := by
  rw [ratio, omegaPair_first, omegaPair_second]
  exact mul_div_cancel_right₀ I (by exact_mod_cast Lemniscate.Omega_ne_zero)

private theorem omegaPair_theta_simple : deriv (multiplier omegaPair) 0 ≠ 0 :=
  multiplier_simple_of_half_le omegaPair (by rw [omegaPair_ratio, I_im]; norm_num)

/-- Two-sided finite-prime bounds and exponent two for the real period Ω/√2. -/
theorem scaled_lemniscate_ridout_unconditional :
    irrationalityExponent scaledLemniscatePeriod = 2 ∧
      ReducedRidoutBound scaledLemniscatePeriod ∧ RidoutBound scaledLemniscatePeriod ∧
      SUnitRidoutBound scaledLemniscatePeriod ∧
      (∀ b : ℕ, 2 ≤ b →
        FixedBaseLowerBound scaledLemniscatePeriod b ∧ fixedBaseExponent scaledLemniscatePeriod b = 1) := by
  have hL : 0 < (ratio omegaPair).im := by simp [omegaPair_ratio]
  have hCM : PreservesLattice omegaPair I :=
    fun _ hz => mul_I_mem_lattice omegaPair rfl hz
  have hperiod : (Lemniscate.Omega : ℂ) ∈ omegaPair.lattice := by
    simpa only [omegaPair_first] using omegaPair.ω₁_mem_lattice
  exact scaled_lemniscate_ridout omegaPair hL
    LemniscateOmegaNormalization.omegaPair_g₂_eq_four omega_g₃_eq_zero
    hCM omegaPair_theta_simple hperiod

/-- Two-sided finite-prime bounds and exponent two for Legendre's K(1/√2). -/
theorem elliptic_k_ridout_unconditional :
    irrationalityExponent ellipticKHalf = 2 ∧
      ReducedRidoutBound ellipticKHalf ∧ RidoutBound ellipticKHalf ∧ SUnitRidoutBound ellipticKHalf ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound ellipticKHalf b ∧ fixedBaseExponent ellipticKHalf b = 1) := by
  rw [ellipticKHalf_eq_scaledLemniscatePeriod]
  exact scaled_lemniscate_ridout_unconditional

end CmPeriodsRidout
