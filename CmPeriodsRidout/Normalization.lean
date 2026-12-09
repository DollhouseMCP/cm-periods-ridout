import CmPeriodsRidout.Ridout
import CmPeriodsRidout.RationalScaling
import QuadraticPi.EllipticCMPaperNormalization

noncomputable section
namespace CmPeriodsRidout

open QuadraticPi EllipticLatticeScale EllipticLatticeTheta EllipticCMThetaScale
open FinitePrimes

theorem integral_period_ridout
    (L : PeriodPair) (hL : 0 < (ratio L).im)
    (A B a : ℤ) (hg2 : L.g₂ = -4 * (A : ℂ)) (hg3 : L.g₃ = -4 * (B : ℂ))
    (hsimple : deriv (multiplier L) 0 ≠ 0)
    (hdisc : 4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 ≠ 0) (hchart : (a : ℂ) ^ 3 + A * a + B ≠ 0)
    (d : ℕ) (hd : 0 < d)
    (hgen : EllipticCMAction.PreservesLattice L (Complex.I * (Real.sqrt (d : ℝ) : ℂ)))
    (x : ℝ) (hx : x ≠ 0) (hperiod : (x : ℂ) ∈ L.lattice) :
    RidoutBound x := by
  have him : (Complex.I * (Real.sqrt (d : ℝ) : ℂ)).im ≠ 0 := by
    simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    exact (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
  have hirr := (EllipticCMExponentConclusion.cm_integral_period_main L hL A B hg2 hg3 hsimple
    hdisc _ him hgen x hx hperiod).1
  exact ridout_of_reduced hirr
    (integral_period_ridout_reduced L hL A B a hg2 hg3 hsimple hdisc hchart d hd hgen x hx hperiod)

open EllipticRationalIntegralModel in
private theorem rational_period_ridout
    (L : PeriodPair) (hL : 0 < (ratio L).im)
    (A B : ℚ) (hg2 : L.g₂ = -4 * (A : ℂ)) (hg3 : L.g₃ = -4 * (B : ℂ))
    (hsimple : deriv (multiplier L) 0 ≠ 0) (hdisc : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (α : ℂ) (hCM : EllipticCMAction.PreservesLattice L α) (hnonint : ∀ n : ℤ, α ≠ (n : ℂ))
    (x : ℝ) (hx : x ≠ 0) (hperiod : (x : ℂ) ∈ L.lattice) :
    RidoutBound x := by
  let D := denominator A B
  let s : ℚ := (D : ℚ)⁻¹
  have hD : (D : ℚ) ≠ 0 := by exact_mod_cast (denominator_pos A B).ne'
  have hs : s ≠ 0 := inv_ne_zero hD
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  let L' := scale L (s : ℂ) hsC
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have hA : (integralA A B : ℂ) = (D : ℂ) ^ 4 * (A : ℂ) := by exact_mod_cast integralA_eq A B
  have hB : (integralB A B : ℂ) = (D : ℂ) ^ 6 * (B : ℂ) := by exact_mod_cast integralB_eq A B
  have hL' : 0 < (ratio L').im := by dsimp only [L']; rwa [ratio_scale]
  have hn := (EllipticCMNormalization.normalized_invariants_iff L (s : ℂ) hsC
    (integralA A B) (integralB A B)).mpr ⟨by
      rw [hg2, hA]
      dsimp only [s]
      push_cast
      field_simp, by
      rw [hg3, hB]
      dsimp only [s]
      push_cast
      field_simp⟩
  have ht := (simple_zero_scale_iff L hL (s : ℂ) hsC).mpr hsimple
  have hCM' := (preservesLattice_scale_iff L (s : ℂ) hsC α).mpr hCM
  have hα := EllipticCMPaperNormalization.noninteger_lattice_multiplier_nonreal L α hCM hnonint
  obtain ⟨d, hd, hgen⟩ := EllipticCMPeriodGrid.exists_quadratic_lattice_action L' α hα hCM'
  obtain ⟨a, hchart⟩ := EllipticCMExponentConclusion.exists_integral_chart (integralA A B) (integralB A B)
  have hx' : (((s : ℝ) * x : ℝ) : ℂ) ∈ L'.lattice := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ratCast] using
      (mul_mem_scale_lattice L (s : ℂ) hsC (x : ℂ)).mpr hperiod
  have hr := integral_period_ridout L' hL' (integralA A B) (integralB A B) a hn.1 hn.2
    ht (by exact_mod_cast integral_discriminant_ne_zero A B hdisc) hchart d hd hgen
    ((s : ℝ) * x) (mul_ne_zero hsR hx) hx'
  simpa only [Rat.cast_inv, ← mul_assoc, inv_mul_cancel₀ hsR, one_mul] using
    hr.rat_mul s⁻¹ (inv_ne_zero hs)

/-- The same explicit lattice, differential, CM and theta inputs as the
ordinary period theorem for rational Weierstrass curves. -/
theorem paper_period_ridout (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (L : PeriodPair) (hL : 0 < (ratio L).im)
    (hg2 : L.g₂ = -4 * ((W.toShortNF • W).a₄ : ℂ))
    (hg3 : L.g₃ = -4 * ((W.toShortNF • W).a₆ : ℂ))
    (hsimple : deriv (multiplier L) 0 ≠ 0)
    (α : ℂ) (hCM : EllipticCMAction.PreservesLattice L α) (hnonint : ∀ n : ℤ, α ≠ (n : ℂ))
    (r : ℚ) (hr : r ≠ 0) (x : ℝ) (hx : x ≠ 0)
    (hperiod : (x : ℂ) ∈ (scale L (r : ℂ) (by exact_mod_cast hr)).lattice) :
    ReducedRidoutBound x ∧ RidoutBound x ∧ SUnitRidoutBound x ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound x b ∧ fixedBaseExponent x b = 1) := by
  have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  let y := x / (r : ℝ)
  have he : (r : ℝ) * y = x := by dsimp [y]; field_simp
  have heC : (r : ℂ) * (y : ℂ) = (x : ℂ) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ratCast] using congrArg Complex.ofReal he
  have hy : (y : ℂ) ∈ L.lattice := by
    apply (mul_mem_scale_lattice L (r : ℂ) hrC (y : ℂ)).mp
    rw [heC]
    exact hperiod
  have h := (rational_period_ridout L hL (W.toShortNF • W).a₄ (W.toShortNF • W).a₆
    hg2 hg3 hsimple (EllipticCMPaperNormalization.short_discriminant_ne_zero W) α hCM hnonint
    y (div_ne_zero hx hrR) hy).rat_mul r hr
  rw [he] at h
  exact ⟨fun S ε hε => by
      obtain ⟨Q, hQ, hbound⟩ := h S ε hε
      exact ⟨Q, hQ, fun p q hq hp _ => hbound p q hq hp⟩,
    h, s_unit_of_ridout hx h, fun b hb => by
      have hf := fixed_base_of_denominator (denominator_ridout_of_ridout hx h) b hb
      exact ⟨hf, fixed_base_exponent_eq_one hb hf⟩⟩

end CmPeriodsRidout
