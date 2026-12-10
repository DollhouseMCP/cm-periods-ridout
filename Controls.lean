import CmPeriodsRidout
import CmPeriodsRidout.Upstream

set_option warningAsError true
set_option autoImplicit false
noncomputable section

namespace CmPeriodsRidout
open QuadraticPi EllipticLatticeScale EllipticLatticeTheta
open EllipticCMAction FinitePrimes
open scoped BigOperators

#check EllipticCMCofinalMinors.cofinal_full_minors
#check EllipticOriginQuarticLogDeterminant.det_fullSelectedMinor_eq_truncated
#check EllipticOriginPaperUpper.same_minor_paper_upper
#check EllipticDirectUpper.displaced_determinant_log_bound
#check cheap_label_card
#check cheap_numerator_label_card
#check exists_scalarData_twoSided
#check EllipticCMGridSpecialization.grid_displacement
#check EllipticLatticeScale.mul_mem_scale_lattice
#check EllipticCMThetaScale.simple_zero_scale_iff
#check EllipticCMPaperNormalization.paper_period_main_of_noninteger_CM

example : 4 * (0 : ℂ) ^ 3 + 27 * (1 : ℂ) ^ 2 ≠ 0 := by norm_num
example : (0 : ℂ) ^ 3 + 0 * 0 + 1 ≠ 0 := by norm_num
example : 4 * (-4 : ℂ) ^ 3 + 27 * (0 : ℂ) ^ 2 ≠ 0 := by norm_num
example : (1 : ℂ) ^ 3 + (-4 : ℂ) * 1 + 0 ≠ 0 := by norm_num
example (L : PeriodPair) (h : PreservesLattice L eisensteinRoot) :
    PreservesLattice L (Complex.I * (Real.sqrt 3 : ℂ)) := eisenstein_grid L h

example
    (L : PeriodPair) (hL : 0 < (EllipticLatticeTheta.ratio L).im)
    (A B a : ℤ) (hg2 : L.g₂ = -4 * (A : ℂ)) (hg3 : L.g₃ = -4 * (B : ℂ))
    (hsimple : deriv (EllipticLatticeTheta.multiplier L) 0 ≠ 0)
    (hdisc : 4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 ≠ 0) (hchart : (a : ℂ) ^ 3 + A * a + B ≠ 0)
    (d : ℕ) (hd : 0 < d)
    (hgen : EllipticCMAction.PreservesLattice L (Complex.I * (Real.sqrt (d : ℝ) : ℂ)))
    (x : ℝ) (hperiod : (x : ℂ) ∈ L.lattice)
    (Pq Pp : Finset ℕ) (u : ℕ → ℝ) (hdisj : Disjoint Pq Pp)
    (hprime : ∀ b ∈ Pq ∪ Pp, Nat.Prime b) (hu : ∀ b ∈ Pq ∪ Pp, 0 ≤ u b)
    (ν : ℝ) (hν : 0 ≤ ν) (heff : 2 < ν + ((∑ b ∈ Pq, u b) + ∑ b ∈ Pp, u b)) :
    ¬ ∀ Q : ℕ, ∃ (p : ℤ) (q : ℕ), Q ≤ q ∧ p ≠ 0 ∧ |x - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν) ∧
      (∀ b ∈ Pq, u b * Real.log (q : ℝ) ≤ valuationWeight b q) ∧
      (∀ b ∈ Pp, u b * Real.log (q : ℝ) ≤ valuationWeight b p.natAbs) :=
  no_unbounded_twosided_profile L hL A B a hg2 hg3 hsimple hdisc hchart d hd hgen x hperiod Pq Pp u hdisj hprime hu ν hν heff

example
    (L : PeriodPair) (hL : 0 < (EllipticLatticeTheta.ratio L).im)
    (A B a : ℤ) (hg2 : L.g₂ = -4 * (A : ℂ)) (hg3 : L.g₃ = -4 * (B : ℂ))
    (hsimple : deriv (EllipticLatticeTheta.multiplier L) 0 ≠ 0)
    (hdisc : 4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 ≠ 0) (hchart : (a : ℂ) ^ 3 + A * a + B ≠ 0)
    (d : ℕ) (hd : 0 < d)
    (hgen : EllipticCMAction.PreservesLattice L (Complex.I * (Real.sqrt (d : ℝ) : ℂ)))
    (x : ℝ) (hx : x ≠ 0) (hperiod : (x : ℂ) ∈ L.lattice) :
    ReducedRidoutBound x :=
  integral_period_ridout_reduced L hL A B a hg2 hg3 hsimple hdisc hchart d hd hgen x hx hperiod

example
    (L : PeriodPair) (hL : 0 < (ratio L).im)
    (A B a : ℤ) (hg2 : L.g₂ = -4 * (A : ℂ)) (hg3 : L.g₃ = -4 * (B : ℂ))
    (hsimple : deriv (multiplier L) 0 ≠ 0)
    (hdisc : 4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 ≠ 0) (hchart : (a : ℂ) ^ 3 + A * a + B ≠ 0)
    (d : ℕ) (hd : 0 < d)
    (hgen : EllipticCMAction.PreservesLattice L (Complex.I * (Real.sqrt (d : ℝ) : ℂ)))
    (x : ℝ) (hx : x ≠ 0) (hperiod : (x : ℂ) ∈ L.lattice) :
    RidoutBound x :=
  integral_period_ridout L hL A B a hg2 hg3 hsimple hdisc hchart d hd hgen x hx hperiod

example (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (L : PeriodPair) (hL : 0 < (ratio L).im)
    (hg2 : L.g₂ = -4 * ((W.toShortNF • W).a₄ : ℂ))
    (hg3 : L.g₃ = -4 * ((W.toShortNF • W).a₆ : ℂ))
    (hsimple : deriv (multiplier L) 0 ≠ 0)
    (α : ℂ) (hCM : EllipticCMAction.PreservesLattice L α) (hnonint : ∀ n : ℤ, α ≠ (n : ℂ))
    (r : ℚ) (hr : r ≠ 0) (x : ℝ) (hx : x ≠ 0)
    (hperiod : (x : ℂ) ∈ (scale L (r : ℂ) (by exact_mod_cast hr)).lattice) :
    ReducedRidoutBound x ∧ RidoutBound x ∧ SUnitRidoutBound x ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound x b ∧ fixedBaseExponent x b = 1) :=
  paper_period_ridout W L hL hg2 hg3 hsimple α hCM hnonint r hr x hx hperiod

example
    (L : PeriodPair) (hL : 0 < (ratio L).im) (hg2 : L.g₂ = 0) (hg3 : L.g₃ = -4)
    (hCM : PreservesLattice L eisensteinRoot) (hsimple : deriv (multiplier L) 0 ≠ 0)
    (hΩ : omega3 ≠ 0) (hperiod : (omega3 : ℂ) ∈ L.lattice) :
    ReducedRidoutBound omega3 ∧ RidoutBound omega3 ∧ SUnitRidoutBound omega3 ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound omega3 b ∧ fixedBaseExponent omega3 b = 1) :=
  omega3_ridout L hL hg2 hg3 hCM hsimple hΩ hperiod

example
    (L : PeriodPair) (hL : 0 < (ratio L).im) (hg2 : L.g₂ = 4) (hg3 : L.g₃ = 0)
    (hCM : PreservesLattice L Complex.I) (hsimple : deriv (multiplier L) 0 ≠ 0)
    (hperiod : (Lemniscate.Omega : ℂ) ∈ L.lattice) :
    irrationalityExponent scaledLemniscatePeriod = 2 ∧
      ReducedRidoutBound scaledLemniscatePeriod ∧ RidoutBound scaledLemniscatePeriod ∧
      SUnitRidoutBound scaledLemniscatePeriod ∧
      (∀ b : ℕ, 2 ≤ b →
        FixedBaseLowerBound scaledLemniscatePeriod b ∧ fixedBaseExponent scaledLemniscatePeriod b = 1) :=
  scaled_lemniscate_ridout L hL hg2 hg3 hCM hsimple hperiod

example
    (L : PeriodPair) (hL : 0 < (ratio L).im) (hg2 : L.g₂ = 4) (hg3 : L.g₃ = 0)
    (hCM : PreservesLattice L Complex.I) (hsimple : deriv (multiplier L) 0 ≠ 0)
    (hperiod : (Lemniscate.Omega : ℂ) ∈ L.lattice) :
    irrationalityExponent ellipticKHalf = 2 ∧
      ReducedRidoutBound ellipticKHalf ∧ RidoutBound ellipticKHalf ∧ SUnitRidoutBound ellipticKHalf ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound ellipticKHalf b ∧ fixedBaseExponent ellipticKHalf b = 1) :=
  elliptic_k_ridout L hL hg2 hg3 hCM hsimple hperiod

example : ellipticKHalf = scaledLemniscatePeriod :=
  ellipticKHalf_eq_scaledLemniscatePeriod

example : 0 < ellipticKHalf := by
  rw [ellipticKHalf_eq_scaledLemniscatePeriod]
  exact div_pos Lemniscate.Omega_pos (Real.sqrt_pos.mpr (by norm_num))

example :
    irrationalityExponent scaledLemniscatePeriod = 2 ∧
      ReducedRidoutBound scaledLemniscatePeriod ∧ RidoutBound scaledLemniscatePeriod ∧
      SUnitRidoutBound scaledLemniscatePeriod ∧
      (∀ b : ℕ, 2 ≤ b →
        FixedBaseLowerBound scaledLemniscatePeriod b ∧ fixedBaseExponent scaledLemniscatePeriod b = 1) :=
  scaled_lemniscate_ridout_unconditional

example :
    irrationalityExponent ellipticKHalf = 2 ∧
      ReducedRidoutBound ellipticKHalf ∧ RidoutBound ellipticKHalf ∧ SUnitRidoutBound ellipticKHalf ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound ellipticKHalf b ∧ fixedBaseExponent ellipticKHalf b = 1) :=
  elliptic_k_ridout_unconditional

example : 0 < omega3 :=
  omega3_pos

example :
    irrationalityExponent omega3 = 2 ∧
      ReducedRidoutBound omega3 ∧ RidoutBound omega3 ∧ SUnitRidoutBound omega3 ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound omega3 b ∧ fixedBaseExponent omega3 b = 1) :=
  @omega3_ridout_unconditional

end CmPeriodsRidout
