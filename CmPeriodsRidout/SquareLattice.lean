import CmPeriodsRidout.Pilots
import QuadraticPi.EllipticLatticeTheta
import QuadraticPi.LemniscateOmegaNormalization
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace CmPeriodsRidout

open Complex QuadraticPi EllipticLatticeTheta LemniscatePeriod
open EllipticCMAction FinitePrimes

private def pairedJacobiTerm (q : ℂ) (k : ℕ) : ℂ :=
  -(2 * (k : ℂ) + 1) * (-1) ^ k * q ^ (k * (k + 1))

private theorem pairedJacobiTerm_norm_le {q : ℂ} (hq : ‖q‖ ^ 2 ≤ 1 / 8)
    (k : ℕ) (hk : 1 ≤ k) : ‖pairedJacobiTerm q k‖ ≤ (3 / 8 : ℝ) ^ k := by
  have hcoef (n : ℕ) : 2 * (n : ℝ) + 1 ≤ 3 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      push_cast
      rw [pow_succ]
      linarith [show 0 ≤ (n : ℝ) by positivity]
  have hq1 : ‖q‖ ≤ 1 := by nlinarith [sq_nonneg (‖q‖ - 1)]
  have hexp : 2 * k ≤ k * (k + 1) := by
    simpa only [mul_comm 2 k] using Nat.mul_le_mul_left k (show 2 ≤ k + 1 by omega)
  have hqpow : ‖q‖ ^ (k * (k + 1)) ≤ (1 / 8 : ℝ) ^ k := calc
    _ ≤ ‖q‖ ^ (2 * k) := pow_le_pow_of_le_one (norm_nonneg _) hq1 hexp
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hq k
  have hcast : 2 * (k : ℂ) + 1 = ((2 * (k : ℝ) + 1 : ℝ) : ℂ) := by simp
  simp only [pairedJacobiTerm, norm_mul, norm_neg, norm_pow, norm_one, one_pow, mul_one,
    hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (k : ℝ) + 1)]
  calc
    _ ≤ 3 ^ k * (1 / 8 : ℝ) ^ k :=
      mul_le_mul (hcoef k) hqpow (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

/-- The shifted Jacobi derivative at the square ratio has a nonzero leading
pair after division by `2πi`, and the other pairs have total norm at most 3/5. -/
private theorem squareJacobiDerivative_ne_zero :
    jacobiTheta₂' (-((1 + I) / 2)) I ≠ 0 := by
  let z : ℂ := -((1 + I) / 2)
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  let q : ℂ := exp ((Real.pi : ℂ) * I * I)
  let f (n : ℤ) : ℂ := (n : ℂ) * (-1) ^ n * q ^ (n * (n - 1))
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  have hterm (n : ℤ) : jacobiTheta₂_term n z I = (-1) ^ n * q ^ (n * (n - 1)) := by
    have hshift : 2 * (Real.pi : ℂ) * I * n * z + (Real.pi : ℂ) * I * (n : ℂ) ^ 2 * I =
        (n : ℂ) * (-((Real.pi : ℂ) * I)) +
          ((n * (n - 1) : ℤ) : ℂ) * ((Real.pi : ℂ) * I * I) := by
      dsimp [z]
      push_cast
      ring
    rw [jacobiTheta₂_term, hshift, exp_add, exp_int_mul, exp_int_mul, exp_neg_pi_mul_I]
  intro hz
  change jacobiTheta₂' z I = 0 at hz
  have hn (n : ℤ) : c⁻¹ * jacobiTheta₂'_term n z I = f n := calc
    _ = (c⁻¹ * c) * (n : ℂ) * jacobiTheta₂_term n z I := by
      change c⁻¹ * (c * (n : ℂ) * jacobiTheta₂_term n z I) = _
      ring
    _ = _ := by simp only [inv_mul_cancel₀ hc, one_mul, hterm, f, mul_assoc]
  have hs := (hasSum_jacobiTheta₂'_term z (τ := I) (by simp)).mul_left c⁻¹
  have hsum : HasSum f 0 := by simpa only [hn, hz, mul_zero] using hs

  -- Negate the integer index before pairing, so each pair is (-k, k+1).
  have hpair (k : ℕ) : f (-(k : ℤ)) + f ((k : ℤ) + 1) = pairedJacobiTerm q k := by
    have e₁ : -(k : ℤ) * (-(k : ℤ) - 1) = ((k * (k + 1) : ℕ) : ℤ) := by
      push_cast
      ring
    have e₂ : ((k : ℤ) + 1) * ((k : ℤ) + 1 - 1) = ((k * (k + 1) : ℕ) : ℤ) := by
      push_cast
      ring
    have hsign₁ : (-1 : ℂ) ^ (-(k : ℤ)) = (-1 : ℂ) ^ k := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one]
    have hsign₂ : (-1 : ℂ) ^ ((k : ℤ) + 1) = (-1 : ℂ) ^ k * (-1) := by
      rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by simp, zpow_natCast, pow_succ]
    simp only [f, pairedJacobiTerm, e₁, e₂, hsign₁, hsign₂, zpow_natCast,
      Int.cast_neg, Int.cast_natCast, Int.cast_add, Int.cast_one]
    ring
  have hneg : HasSum (fun n : ℤ => f (-n)) 0 := (Equiv.neg ℤ).hasSum_iff.mpr hsum
  have hpaired : HasSum (pairedJacobiTerm q) 0 := by
    simpa only [neg_neg, hpair] using hneg.nat_add_neg_add_one

  have hq_norm : ‖q‖ = Real.exp (-Real.pi) := by
    simp only [q, mul_assoc, show I * I = -1 by simpa only [pow_two] using I_sq,
      mul_neg_one, norm_exp, neg_re, ofReal_re]
  have hq : ‖q‖ ≤ 1 / 4 := by
    rw [hq_norm, Real.exp_neg, ← one_div]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr
      (by linarith [Real.add_one_le_exp Real.pi, Real.pi_gt_three])
  have hq2 : ‖q‖ ^ 2 < 1 / 8 :=
    (pow_le_pow_left₀ (norm_nonneg _) hq 2).trans_lt (by norm_num)
  have htail : HasSum (fun k : ℕ => pairedJacobiTerm q (k + 1)) (1 : ℂ) := by
    have h := (hasSum_nat_add_iff' 1).mpr hpaired
    simpa [Finset.sum_range_one, pairedJacobiTerm] using h
  have hgeom : HasSum (fun k : ℕ => (3 / 8 : ℝ) ^ (k + 1)) (3 / 5 : ℝ) := by
    have h := (hasSum_nat_add_iff' 1).mpr
      (hasSum_geometric_of_abs_lt_one (r := 3 / 8) (by norm_num))
    norm_num [Finset.sum_range_one] at h ⊢
    exact h
  have hbound := htail.norm_le_of_bounded hgeom
    (fun k => pairedJacobiTerm_norm_le hq2.le (k + 1) (by omega))
  norm_num at hbound

private theorem omegaPair_ratio : ratio omegaPair = I := by
  rw [ratio, omegaPair_first, omegaPair_second]
  exact mul_div_cancel_right₀ I (by exact_mod_cast Lemniscate.Omega_ne_zero)

private theorem omegaPair_theta_simple : deriv (multiplier omegaPair) 0 ≠ 0 := by
  have hL : 0 < (ratio omegaPair).im := by simp [omegaPair_ratio]
  rw [multiplier_deriv omegaPair hL, argument, zero_div, zero_sub, omegaPair_ratio]
  exact div_ne_zero squareJacobiDerivative_ne_zero (first_period_ne_zero omegaPair)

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
