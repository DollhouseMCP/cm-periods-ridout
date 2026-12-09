import CmPeriodsRidout.Normalization
import QuadraticPi.LemniscateTarget

noncomputable section
namespace CmPeriodsRidout

open QuadraticPi EllipticLatticeScale EllipticLatticeTheta EllipticCMThetaScale
open EllipticCMAction FinitePrimes
open MeasureTheory

/-- Real period of the canonical differential on the Eisenstein model. -/
def omega3 : ℝ :=
  ∫ x in Set.Ioi (-1 : ℝ), 1 / Real.sqrt (x ^ 3 + 1)

/-- The Eisenstein cube root whose associated rectangular generator is i√3. -/
def eisensteinRoot : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

theorem eisenstein_grid (L : PeriodPair) (hCM : PreservesLattice L eisensteinRoot) :
    PreservesLattice L (Complex.I * (Real.sqrt 3 : ℂ)) := by
  have h := preserves_twice_sub_intCast L eisensteinRoot hCM (-1)
  convert h using 1
  simp only [eisensteinRoot, Int.cast_neg, Int.cast_one]
  ring

private theorem eisenstein_discriminant : 4 * (0 : ℂ) ^ 3 + 27 * (1 : ℂ) ^ 2 ≠ 0 := by
  norm_num

private theorem eisenstein_chart : (0 : ℂ) ^ 3 + 0 * 0 + 1 ≠ 0 := by norm_num

/-- The canonical real period on y² = x³ + 1, using its full period lattice
and the rectangular subgrid in the order with d = 3. -/
theorem omega3_ridout
    (L : PeriodPair) (hL : 0 < (ratio L).im) (hg2 : L.g₂ = 0) (hg3 : L.g₃ = -4)
    (hCM : PreservesLattice L eisensteinRoot) (hsimple : deriv (multiplier L) 0 ≠ 0)
    (hΩ : omega3 ≠ 0) (hperiod : (omega3 : ℂ) ∈ L.lattice) :
    ReducedRidoutBound omega3 ∧ RidoutBound omega3 ∧ SUnitRidoutBound omega3 ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound omega3 b ∧ fixedBaseExponent omega3 b = 1) := by
  have hgen : PreservesLattice L (Complex.I * (Real.sqrt ((3 : ℕ) : ℝ) : ℂ)) := by
    simpa only [Nat.cast_ofNat] using eisenstein_grid L hCM
  have h := integral_period_ridout L hL 0 1 0 (by simpa using hg2) (by simpa using hg3)
    (by exact hsimple) (by simpa using eisenstein_discriminant) (by simpa using eisenstein_chart)
    3 (by decide) hgen omega3 hΩ hperiod
  exact ⟨fun S ε hε => by
      obtain ⟨Q, hQ, hbound⟩ := h S ε hε
      exact ⟨Q, hQ, fun p q hq hp _ => hbound p q hq hp⟩,
    h, s_unit_of_ridout hΩ h, fun b hb => by
      have hf := fixed_base_of_denominator (denominator_ridout_of_ridout hΩ h) b hb
      exact ⟨hf, fixed_base_exponent_eq_one hb hf⟩⟩

/-- Legendre's complete elliptic integral at the modulus 1/√2. -/
def ellipticKHalf : ℝ :=
  ∫ t in (0 : ℝ)..1, 1 / (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2 / 2))

/-- The denominator-cleared square-lattice period, expressed using Ω. -/
def scaledLemniscatePeriod : ℝ := Lemniscate.Omega / Real.sqrt 2

private theorem scale_ne_zero : ((Real.sqrt 2)⁻¹ : ℝ) ≠ 0 :=
  inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))

private theorem square_discriminant : 4 * (-4 : ℂ) ^ 3 + 27 * (0 : ℂ) ^ 2 ≠ 0 := by norm_num

private theorem square_chart : (1 : ℂ) ^ 3 + (-4 : ℂ) * 1 + 0 ≠ 0 := by norm_num

/-- Scaling the canonical square lattice for y² = x³ − x by 1/√2 gives
the model y² = x³ − 4x. Its real period is Ω/√2. -/
theorem scaled_lemniscate_ridout
    (L : PeriodPair) (hL : 0 < (ratio L).im) (hg2 : L.g₂ = 4) (hg3 : L.g₃ = 0)
    (hCM : PreservesLattice L Complex.I) (hsimple : deriv (multiplier L) 0 ≠ 0)
    (hperiod : (Lemniscate.Omega : ℂ) ∈ L.lattice) :
    irrationalityExponent scaledLemniscatePeriod = 2 ∧
      ReducedRidoutBound scaledLemniscatePeriod ∧ RidoutBound scaledLemniscatePeriod ∧
      SUnitRidoutBound scaledLemniscatePeriod ∧
      (∀ b : ℕ, 2 ≤ b →
        FixedBaseLowerBound scaledLemniscatePeriod b ∧ fixedBaseExponent scaledLemniscatePeriod b = 1) := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast scale_ne_zero
  let L' := scale L (s : ℂ) hs
  have hs2 : (s : ℂ) ^ 2 = 1 / 2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have he : s ^ 2 = 1 / 2 := by
      dsimp [s]
      rw [inv_pow, hsq]
      norm_num
    exact_mod_cast he
  have hs4 : (s : ℂ) ^ 4 = (1 / 2) ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hs2]
  have hg := (EllipticCMNormalization.normalized_invariants_iff L (s : ℂ) hs (-4) 0).mpr
    ⟨by rw [hg2, hs4]; norm_num, by simp [hg3]⟩
  have hL' : 0 < (ratio L').im := by dsimp only [L']; rwa [ratio_scale]
  have hsimple' := (simple_zero_scale_iff L hL (s : ℂ) hs).mpr hsimple
  have hCM' := (preservesLattice_scale_iff L (s : ℂ) hs Complex.I).mpr hCM
  have hgen : PreservesLattice L' (Complex.I * (Real.sqrt ((1 : ℕ) : ℝ) : ℂ)) := by simpa using hCM'
  have hperiod' : (scaledLemniscatePeriod : ℂ) ∈ L'.lattice := by
    have hm := (mul_mem_scale_lattice L (s : ℂ) hs (Lemniscate.Omega : ℂ)).mpr hperiod
    simpa [scaledLemniscatePeriod, s, div_eq_mul_inv, mul_comm] using hm
  have hne : scaledLemniscatePeriod ≠ 0 :=
    div_ne_zero Lemniscate.Omega_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num))
  have h := integral_period_ridout L' hL' (-4) 0 1 hg.1 hg.2 hsimple'
    (by simpa using square_discriminant) (by simpa using square_chart)
    1 (by decide) hgen scaledLemniscatePeriod hne hperiod'
  have hm := EllipticCMExponentConclusion.cm_integral_period_main L' hL' (-4) 0 hg.1 hg.2 hsimple'
    (by simpa using square_discriminant) Complex.I (by simp) hCM' scaledLemniscatePeriod hne hperiod'
  exact ⟨hm.2.1, fun S ε hε => by
      obtain ⟨Q, hQ, hbound⟩ := h S ε hε
      exact ⟨Q, hQ, fun p q hq hp _ => hbound p q hq hp⟩,
    h, s_unit_of_ridout hne h, fun b hb => by
      have hf := fixed_base_of_denominator (denominator_ridout_of_ridout hne h) b hb
      exact ⟨hf, fixed_base_exponent_eq_one hb hf⟩⟩

/-- The Legendre-integral form, with the classical change of variable
between the two integral definitions supplied explicitly. -/
theorem elliptic_k_ridout
    (L : PeriodPair) (hL : 0 < (ratio L).im) (hg2 : L.g₂ = 4) (hg3 : L.g₃ = 0)
    (hCM : PreservesLattice L Complex.I) (hsimple : deriv (multiplier L) 0 ≠ 0)
    (hperiod : (Lemniscate.Omega : ℂ) ∈ L.lattice)
    (hK : ellipticKHalf = scaledLemniscatePeriod) :
    irrationalityExponent ellipticKHalf = 2 ∧
      ReducedRidoutBound ellipticKHalf ∧ RidoutBound ellipticKHalf ∧ SUnitRidoutBound ellipticKHalf ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound ellipticKHalf b ∧ fixedBaseExponent ellipticKHalf b = 1) := by
  rw [hK]
  exact scaled_lemniscate_ridout L hL hg2 hg3 hCM hsimple hperiod

end CmPeriodsRidout
