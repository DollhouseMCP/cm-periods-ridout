import QuadraticPi.EllipticLatticeTheta
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section
namespace CmPeriodsRidout

open Complex QuadraticPi EllipticLatticeTheta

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

/-- At the shifted half-period the leading Jacobi pair is nonzero, and the
remaining pairs have total norm at most 3/5 after division by `2πi`. -/
theorem shiftedJacobiDerivative_ne_zero (τ : ℂ) (hτ : 0 < τ.im)
    (hq : ‖exp ((Real.pi : ℂ) * I * τ)‖ ^ 2 ≤ 1 / 8) :
    jacobiTheta₂' (-((1 + τ) / 2)) τ ≠ 0 := by
  let z : ℂ := -((1 + τ) / 2)
  let c : ℂ := 2 * (Real.pi : ℂ) * I
  let q : ℂ := exp ((Real.pi : ℂ) * I * τ)
  let f (n : ℤ) : ℂ := (n : ℂ) * (-1) ^ n * q ^ (n * (n - 1))
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  have hterm (n : ℤ) : jacobiTheta₂_term n z τ = (-1) ^ n * q ^ (n * (n - 1)) := by
    have hshift : 2 * (Real.pi : ℂ) * I * n * z + (Real.pi : ℂ) * I * (n : ℂ) ^ 2 * τ =
        (n : ℂ) * (-((Real.pi : ℂ) * I)) +
          ((n * (n - 1) : ℤ) : ℂ) * ((Real.pi : ℂ) * I * τ) := by
      dsimp [z]
      push_cast
      ring
    rw [jacobiTheta₂_term, hshift, exp_add, exp_int_mul, exp_int_mul, exp_neg_pi_mul_I]
  intro hz
  change jacobiTheta₂' z τ = 0 at hz
  have hn (n : ℤ) : c⁻¹ * jacobiTheta₂'_term n z τ = f n := calc
    _ = (c⁻¹ * c) * (n : ℂ) * jacobiTheta₂_term n z τ := by
      change c⁻¹ * (c * (n : ℂ) * jacobiTheta₂_term n z τ) = _
      ring
    _ = _ := by simp only [inv_mul_cancel₀ hc, one_mul, hterm, f, mul_assoc]
  have hs := (hasSum_jacobiTheta₂'_term z (τ := τ) hτ).mul_left c⁻¹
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

  have htail : HasSum (fun k : ℕ => pairedJacobiTerm q (k + 1)) (1 : ℂ) := by
    have h := (hasSum_nat_add_iff' 1).mpr hpaired
    simpa [Finset.sum_range_one, pairedJacobiTerm] using h
  have hgeom : HasSum (fun k : ℕ => (3 / 8 : ℝ) ^ (k + 1)) (3 / 5 : ℝ) := by
    have h := (hasSum_nat_add_iff' 1).mpr
      (hasSum_geometric_of_abs_lt_one (r := 3 / 8) (by norm_num))
    norm_num [Finset.sum_range_one] at h ⊢
    exact h
  have hbound := htail.norm_le_of_bounded hgeom
    (fun k => pairedJacobiTerm_norm_le hq (k + 1) (by omega))
  norm_num at hbound

/-- The uniform tail estimate applies when the ratio has imaginary part at
least one half. -/
theorem multiplier_simple_of_half_le (L : PeriodPair) (hL : 1 / 2 ≤ (ratio L).im) :
    deriv (multiplier L) 0 ≠ 0 := by
  have hpos : 0 < (ratio L).im := by linarith
  have hnorm : ‖exp ((Real.pi : ℂ) * I * ratio L)‖ ^ 2 =
      Real.exp (-(2 * Real.pi * (ratio L).im)) := by
    rw [norm_exp, pow_two, ← Real.exp_add]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have he : 8 < Real.exp Real.pi := by
    have hb : (7 / 4 : ℝ) < Real.exp (Real.pi / 4) := by
      linarith [Real.add_one_le_exp (Real.pi / 4), Real.pi_gt_three]
    have hp := pow_lt_pow_left₀ hb (by norm_num) (by decide : (4 : ℕ) ≠ 0)
    rw [show Real.exp (Real.pi / 4) ^ 4 = Real.exp Real.pi by
      rw [pow_succ, pow_succ, pow_succ, pow_one, ← Real.exp_add, ← Real.exp_add,
        ← Real.exp_add]
      congr 1; ring] at hp
    norm_num at hp
    linarith
  have hq : ‖exp ((Real.pi : ℂ) * I * ratio L)‖ ^ 2 ≤ 1 / 8 := by
    rw [hnorm]
    calc
      _ ≤ Real.exp (-Real.pi) := Real.exp_le_exp.mpr (by
        nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hL)])
      _ ≤ _ := by
        rw [Real.exp_neg, ← one_div]
        exact (div_le_iff₀ (Real.exp_pos _)).mpr (by linarith)
  rw [multiplier_deriv L hpos, argument, zero_div, zero_sub]
  exact div_ne_zero (shiftedJacobiDerivative_ne_zero _ hpos hq) (first_period_ne_zero L)

end CmPeriodsRidout
