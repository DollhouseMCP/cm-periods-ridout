import CmPeriodsRidout.CurvePeriods
import CmPeriodsRidout.SqrtTwoRationalPilot
import CmPeriodsRidout.ThetaSimplicity
import Mathlib.NumberTheory.Modular

/-!
# Modular reduction of a supplied period pair

The ratio is ω₂ / ω₁, so the modular group acts on the column (ω₂, ω₁).
Reduction changes the generators while keeping the full lattice. We apply
theta simplicity at the reduced ratio. Both arithmetic theorems start with
a supplied pair matching the short model of the curve.
-/

noncomputable section
namespace CmPeriodsRidout.CurveBridge

open QuadraticPi EllipticCMAction EllipticLatticeScale EllipticLatticeTheta FinitePrimes
open scoped MatrixGroups UpperHalfPlane

private theorem det_one (g : SL(2, ℤ)) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  simpa only [Matrix.det_fin_two] using g.property

/-- For g = [[a,b],[c,d]], use (dω₁ + cω₂, bω₁ + aω₂) as ordered generators. -/
def rebasis (L : PeriodPair) (g : SL(2, ℤ)) : PeriodPair where
  ω₁ := (g 1 1 : ℂ) * L.ω₁ + (g 1 0 : ℂ) * L.ω₂
  ω₂ := (g 0 1 : ℂ) * L.ω₁ + (g 0 0 : ℂ) * L.ω₂
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro x y h
    have hd : (g 0 0 : ℝ) * g 1 1 - (g 0 1 : ℝ) * g 1 0 = 1 := by
      exact_mod_cast det_one g
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp L.indep
      (x * g 1 1 + y * g 0 1) (x * g 1 0 + y * g 0 0) (by
        simp only [Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_intCast] at h ⊢
        linear_combination h)
    constructor
    · linear_combination (g 0 0 : ℝ) * h₁ - (g 0 1 : ℝ) * h₂ - x * hd
    · linear_combination (g 1 1 : ℝ) * h₂ - (g 1 0 : ℝ) * h₁ - y * hd

/-- The inverse change of coefficients is integral because the determinant is one. -/
theorem rebasis_lattice (L : PeriodPair) (g : SL(2, ℤ)) :
    (rebasis L g).lattice = L.lattice := by
  ext z
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    simp only [rebasis, Int.cast_add, Int.cast_mul]
    ring
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 0 0 - n * g 0 1, n * g 1 1 - m * g 1 0, ?_⟩
    have hd : (g 0 0 : ℂ) * g 1 1 - (g 0 1 : ℂ) * g 1 0 = 1 := by
      exact_mod_cast det_one g
    simp only [rebasis, Int.cast_sub, Int.cast_mul]
    linear_combination ((m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂) * hd

theorem rebasis_G (L : PeriodPair) (g : SL(2, ℤ)) (k : ℕ) :
    (rebasis L g).G k = L.G k := by
  rw [PeriodPair.G, PeriodPair.G, rebasis_lattice]

theorem rebasis_g₂ (L : PeriodPair) (g : SL(2, ℤ)) : (rebasis L g).g₂ = L.g₂ := by
  rw [PeriodPair.g₂, PeriodPair.g₂, rebasis_G]

theorem rebasis_g₃ (L : PeriodPair) (g : SL(2, ℤ)) : (rebasis L g).g₃ = L.g₃ := by
  rw [PeriodPair.g₃, PeriodPair.g₃, rebasis_G]

theorem preservesLattice_rebasis_iff (L : PeriodPair) (g : SL(2, ℤ)) (α : ℂ) :
    PreservesLattice (rebasis L g) α ↔ PreservesLattice L α := by
  unfold PreservesLattice
  rw [rebasis_lattice]

theorem rebasis_scale_lattice (L : PeriodPair) (g : SL(2, ℤ)) (s : ℂ) (hs : s ≠ 0) :
    (scale (rebasis L g) s hs).lattice = (scale L s hs).lattice := by
  ext z
  rw [mem_scale_lattice, mem_scale_lattice, rebasis_lattice]

/-- The ratio of the new generators is exactly Mathlib's modular action. -/
theorem ratio_rebasis (L : PeriodPair) (hL : 0 < (ratio L).im) (g : SL(2, ℤ)) :
    ratio (rebasis L g) = ((g • (⟨ratio L, hL⟩ : ℍ) : ℍ) : ℂ) := by
  have hw : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero (0 : Fin 2)
  have he (a b : ℤ) : ((b : ℂ) * L.ω₁ + (a : ℂ) * L.ω₂) / L.ω₁ =
      (a : ℂ) * ratio L + b := by
    rw [add_div, mul_div_cancel_right₀ _ hw, mul_div_assoc, add_comm]
    rfl
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_mk]
  simp only [algebraMap_int_eq, Int.coe_castRingHom, Complex.ofReal_intCast]
  rw [← he, ← he, div_div_div_cancel_right₀ hw]
  rfl

theorem rebasis_orientation (L : PeriodPair) (hL : 0 < (ratio L).im) (g : SL(2, ℤ)) :
    0 < (ratio (rebasis L g)).im := by
  rw [ratio_rebasis L hL, UpperHalfPlane.coe_im]
  exact UpperHalfPlane.im_pos _

/-- Fundamental-domain reduction gives the sharp lower bound and hence the
height needed by the theta estimate. -/
theorem exists_rebasis_mem_fd (L : PeriodPair) (hL : 0 < (ratio L).im) :
    ∃ g : SL(2, ℤ), g • (⟨ratio L, hL⟩ : ℍ) ∈ ModularGroup.fd ∧
      Real.sqrt 3 / 2 ≤ (ratio (rebasis L g)).im ∧
      1 / 2 ≤ (ratio (rebasis L g)).im := by
  let τ : ℍ := ⟨ratio L, hL⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨g, hg, ?_⟩
  rw [ratio_rebasis L hL, UpperHalfPlane.coe_im]
  have h₃ : Real.sqrt 3 / 2 ≤ (g • τ).im := by
    rw [div_le_iff₀ (by norm_num), Real.sqrt_le_iff]
    exact ⟨mul_nonneg (g • τ).im_pos.le (by norm_num),
      by nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg]⟩
  exact ⟨h₃, le_trans (div_le_div_of_nonneg_right
    (Real.le_sqrt_of_sq_le (by norm_num : (1 : ℝ) ^ 2 ≤ 3)) (by norm_num)) h₃⟩

/-- Cycle Ridout bounds from an oriented matching pair and a nonintegral CM action. -/
theorem paper_cycle_ridout_of_matching_pair (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (L : PeriodPair) (hL : 0 < (ratio L).im)
    (hg2 : L.g₂ = -4 * ((E.toShortNF • E).a₄ : ℂ))
    (hg3 : L.g₃ = -4 * ((E.toShortNF • E).a₆ : ℂ))
    (α : ℂ) (hCM : PreservesLattice L α) (hnonint : ∀ n : ℤ, α ≠ (n : ℂ))
    (r : ℚ) (hr : r ≠ 0) (x : ℝ) (hx : x ≠ 0)
    (γ : C(ℝ, Curve (E.map (algebraMap ℚ ℂ)))) (hc : γ 0 = γ 1) (ha : Admissible γ 0 1)
    (hi : scaledIntegral (r : ℂ) γ = x) :
    ReducedRidoutBound x ∧ RidoutBound x ∧ SUnitRidoutBound x ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound x b ∧ fixedBaseExponent x b = 1) := by
  obtain ⟨g, _, _, hhalf⟩ := exists_rebasis_mem_fd L hL
  exact paper_cycle_ridout E (rebasis L g) (rebasis_orientation L hL g)
    ((rebasis_g₂ L g).trans hg2) ((rebasis_g₃ L g).trans hg3)
    (multiplier_simple_of_half_le _ hhalf) α ((preservesLattice_rebasis_iff L g α).mpr hCM)
    hnonint r hr x hx γ hc ha hi

/-- The ordinary exponent theorem for a nonzero real member of the scaled lattice. -/
theorem paper_period_main_of_matching_pair (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (L : PeriodPair) (hL : 0 < (ratio L).im)
    (hg2 : L.g₂ = -4 * ((W.toShortNF • W).a₄ : ℂ))
    (hg3 : L.g₃ = -4 * ((W.toShortNF • W).a₆ : ℂ))
    (α : ℂ) (hCM : PreservesLattice L α) (hnonint : ∀ n : ℤ, α ≠ (n : ℂ))
    (r : ℚ) (hr : r ≠ 0) (xi : ℝ) (hxi : xi ≠ 0)
    (hperiod : (xi : ℂ) ∈ (scale L (r : ℂ) (by exact_mod_cast hr)).lattice) :
    Irrational xi ∧ irrationalityExponent xi = 2 ∧ EventualLowerBound xi := by
  obtain ⟨g, _, _, hhalf⟩ := exists_rebasis_mem_fd L hL
  refine EllipticCMPaperNormalization.paper_period_main_of_noninteger_CM W
    (rebasis L g) (rebasis_orientation L hL g)
    ((rebasis_g₂ L g).trans hg2) ((rebasis_g₃ L g).trans hg3)
    (multiplier_simple_of_half_le _ hhalf) α ((preservesLattice_rebasis_iff L g α).mpr hCM)
    hnonint r hr xi hxi ?_
  rwa [rebasis_scale_lattice]

/-! ### Regression below the theta estimate's cutoff -/

namespace SqrtTwo

/-- Shear by T and then swap by S in the column convention of `rebasis`. -/
def shearSwap : SL(2, ℤ) := ⟨!![0, -1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

def sheared : PeriodPair := rebasis (Rectangle.pair R_pos) shearSwap

theorem sheared_generators :
    sheared.ω₁ = (R : ℂ) + Complex.I * (Real.sqrt 2 : ℂ) * R ∧
    sheared.ω₂ = -(R : ℂ) := by
  simp [sheared, rebasis, shearSwap, Rectangle.pair, Rectangle.tau]

theorem sheared_lattice : sheared.lattice = (Rectangle.pair R_pos).lattice :=
  rebasis_lattice _ _

theorem sheared_ratio :
    ratio sheared = -1 / (1 + Complex.I * (Real.sqrt 2 : ℂ)) := by
  rw [ratio, sheared_generators.1, sheared_generators.2]
  have hw : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr R_pos.ne'
  rw [← mul_div_mul_right (-1 : ℂ) (1 + Complex.I * (Real.sqrt 2 : ℂ)) hw,
    add_mul, one_mul, neg_one_mul]

theorem sheared_im : (ratio sheared).im = Real.sqrt 2 / 3 := by
  have hn : Complex.normSq (1 + Complex.I * (Real.sqrt 2 : ℂ)) = 3 := by
    norm_num [Complex.normSq_apply, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [sheared_ratio, Complex.div_im, hn]
  simp [neg_div]

theorem sheared_orientation : 0 < (ratio sheared).im := by
  rw [sheared_im]
  positivity

theorem sheared_im_lt_half : (ratio sheared).im < 1 / 2 := by
  rw [sheared_im, div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]
  norm_num

theorem sheared_invariants :
    sheared.g₂ = -4 * ((E.toShortNF • E).a₄ : ℂ) ∧
    sheared.g₃ = -4 * ((E.toShortNF • E).a₆ : ℂ) :=
  ⟨(rebasis_g₂ _ _).trans paper_invariants.1, (rebasis_g₃ _ _).trans paper_invariants.2⟩

theorem sheared_cm : PreservesLattice sheared Rectangle.tau :=
  (preservesLattice_rebasis_iff _ _ _).mpr (Rectangle.cm R_pos)

attribute [local instance] elliptic

/-- The supplied generators have height strictly below one half. -/
theorem sheared_cycle_ridout :
    ReducedRidoutBound R ∧ RidoutBound R ∧ SUnitRidoutBound R ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound R b ∧ fixedBaseExponent R b = 1) := by
  refine paper_cycle_ridout_of_matching_pair E sheared sheared_orientation
    sheared_invariants.1 sheared_invariants.2 Rectangle.tau sheared_cm noninteger
    (1 : ℚ) one_ne_zero R R_pos.ne' loop loop_closed loop_admissible ?_
  simpa only [scaledIntegral, Rat.cast_one, one_mul, integral] using loop_integral

/-- The same input pair gives the ordinary exponent via its full period lattice. -/
theorem sheared_period_main :
    Irrational R ∧ irrationalityExponent R = 2 ∧ EventualLowerBound R := by
  refine paper_period_main_of_matching_pair E sheared sheared_orientation
    sheared_invariants.1 sheared_invariants.2 Rectangle.tau sheared_cm noninteger
    (1 : ℚ) one_ne_zero R R_pos.ne' ?_
  rw [mem_scale_lattice, sheared_lattice]
  exact ⟨R, (Rectangle.pair R_pos).ω₁_mem_lattice, by simp⟩

end SqrtTwo
end CmPeriodsRidout.CurveBridge
