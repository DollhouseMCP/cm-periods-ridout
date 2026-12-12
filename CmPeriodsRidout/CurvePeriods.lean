import CmPeriodsRidout.InvariantDifferential
import CmPeriodsRidout.Normalization

/-!
# Specified differentials and the rational CM interface

The existing theorem uses the lattice for the canonical differential on the
short model, scaled by r. The change to short form has unit 1. Here the cycle
and the integrand are on the original equation, including its a₁ and a₃ terms.
-/

noncomputable section
namespace CmPeriodsRidout.CurveBridge

open QuadraticPi EllipticLatticeScale EllipticLatticeTheta FinitePrimes

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

def scaledIntegral (r : ℂ) (γ : C(ℝ, Curve W)) : ℂ :=
  ∫ t in (0 : ℝ)..1, r * density γ t

def scaledProject (h : Normalized W L) (r : ℂ) (z : ℂ) := project h (z / r)

theorem scaled_pullback (h : Normalized W L) {r : ℂ} (hr : r ≠ 0) (z v : ℂ) :
    let π := scaledProject h r
    r * omega (π z) (deriv (localCoord (π z) ∘ π) z * v) = v := by
  obtain ⟨hd, hn⟩ := local_derivative h (z / r)
  have hc := hd.hasDerivAt.comp z ((hasDerivAt_id' z).div_const r)
  change r * omega (project h (z / r))
    (deriv ((localCoord (project h (z / r)) ∘ project h) ∘ (fun w => w / r)) z * v) = v
  rw [hc.deriv, omega]
  field_simp

theorem scaled_closed_cycle (h : Normalized W L) {r : ℂ} (hr : r ≠ 0)
    {γ : C(ℝ, Curve W)} (hc : γ 0 = γ 1) (ha : Admissible γ 0 1) :
    (∃ u : C(ℝ, ℂ), scaledProject h r ∘ u = γ ∧ scaledIntegral r γ = u 1 - u 0) ∧
      scaledIntegral r γ ∈ (scale L r hr).lattice := by
  obtain ⟨⟨u, hu, hi⟩, hm⟩ := closed_cycle h hc ha
  have he : scaledIntegral r γ = r * integral γ := intervalIntegral.integral_const_mul _ _
  rw [he, mul_mem_scale_lattice]
  refine ⟨⟨⟨fun t => r * u t, by fun_prop⟩, ?_, ?_⟩, hm⟩
  · funext t
    change project h (r * u t / r) = γ t
    rw [mul_div_cancel_left₀ _ hr]
    exact congrFun hu t
  · rw [hi, mul_sub]; rfl

theorem scaled_periods (h : Normalized W L) {r : ℂ} (hr : r ≠ 0) :
    {d | ∃ γ : C(ℝ, Curve W), γ 0 = γ 1 ∧ Admissible γ 0 1 ∧ scaledIntegral r γ = d} =
      ((scale L r hr).lattice : Set ℂ) := by
  ext d
  constructor
  · rintro ⟨γ, hc, ha, rfl⟩
    exact (scaled_closed_cycle h hr hc ha).2
  · intro hd
    obtain ⟨w, hw, rfl⟩ := (mem_scale_lattice L r hr d).mp hd
    have hw' : w ∈ periods W := by rw [periods_eq_lattice h]; exact hw
    obtain ⟨γ, hc, ha, rfl⟩ := hw'
    exact ⟨γ, hc, ha, intervalIntegral.integral_const_mul _ _⟩

/-- Transfer the two existing invariant hypotheses to the actual original cubic. -/
theorem paper_normalized (E : WeierstrassCurve ℚ)
    (hg2 : L.g₂ = -4 * ((E.toShortNF • E).a₄ : ℂ))
    (hg3 : L.g₃ = -4 * ((E.toShortNF • E).a₆ : ℂ)) :
    Normalized (E.map (algebraMap ℚ ℂ)) L := by
  have h₄ : (E.toShortNF • E).c₄ = E.c₄ := by
    rw [WeierstrassCurve.variableChange_c₄, EllipticCMPaperNormalization.toShortNF_unit]
    simp
  have h₆ : (E.toShortNF • E).c₆ = E.c₆ := by
    rw [WeierstrassCurve.variableChange_c₆, EllipticCMPaperNormalization.toShortNF_unit]
    simp
  rw [WeierstrassCurve.c₄_of_isShortNF] at h₄
  rw [WeierstrassCurve.c₆_of_isShortNF] at h₆
  have h₄' : -48 * ((E.toShortNF • E).a₄ : ℂ) = (E.map (algebraMap ℚ ℂ)).c₄ := by
    rw [WeierstrassCurve.map_c₄, ← h₄]
    simp
  have h₆' : -864 * ((E.toShortNF • E).a₆ : ℂ) = (E.map (algebraMap ℚ ℂ)).c₆ := by
    rw [WeierstrassCurve.map_c₆, ← h₆]
    simp
  unfold WeierstrassCurve.c₄ WeierstrassCurve.b₂ WeierstrassCurve.b₄ at h₄'
  unfold WeierstrassCurve.c₆ WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆ at h₆'
  constructor
  · rw [hg2]
    unfold shortA shift
    linear_combination h₄' / 12
  · rw [hg3]
    unfold shortB shortA shift
    linear_combination h₆' / 216

/-- The existing Ridout conclusion with an actual cycle integral in place of
the scaled-lattice membership hypothesis. -/
theorem paper_cycle_ridout (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (L : PeriodPair) (hL : 0 < (ratio L).im)
    (hg2 : L.g₂ = -4 * ((E.toShortNF • E).a₄ : ℂ))
    (hg3 : L.g₃ = -4 * ((E.toShortNF • E).a₆ : ℂ))
    (hsimple : deriv (multiplier L) 0 ≠ 0)
    (α : ℂ) (hCM : EllipticCMAction.PreservesLattice L α) (hnonint : ∀ n : ℤ, α ≠ (n : ℂ))
    (r : ℚ) (hr : r ≠ 0) (x : ℝ) (hx : x ≠ 0)
    (γ : C(ℝ, Curve (E.map (algebraMap ℚ ℂ)))) (hc : γ 0 = γ 1) (ha : Admissible γ 0 1)
    (hi : scaledIntegral (r : ℂ) γ = x) :
    ReducedRidoutBound x ∧ RidoutBound x ∧ SUnitRidoutBound x ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound x b ∧ fixedBaseExponent x b = 1) := by
  apply paper_period_ridout E L hL hg2 hg3 hsimple α hCM hnonint r hr x hx
  rw [← hi]
  exact (scaled_closed_cycle (paper_normalized E hg2 hg3) (by exact_mod_cast hr) hc ha).2

end CmPeriodsRidout.CurveBridge
