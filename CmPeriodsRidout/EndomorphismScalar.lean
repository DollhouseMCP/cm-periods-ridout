import CmPeriodsRidout.InvariantDifferential
import QuadraticPi.EllipticCMAction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Pointed holomorphic maps on a complex cubic

The analytic interface uses only the curve and its coordinates. The lift and
Liouville argument do not require an addition formula or a group homomorphism.
-/

noncomputable section
namespace CmPeriodsRidout.CurveBridge

open Filter Set Topology QuadraticPi.EllipticCMAction

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

/-- Around each point the map is given in the chosen source and target
coordinates by a complex analytic germ. -/
def HolomorphicInCharts (φ : Curve W → Curve W) : Prop :=
  Continuous φ ∧ ∀ p, ∃ f : ℂ → ℂ, AnalyticAt ℂ f (localCoord p p) ∧
    ∀ᶠ q in 𝓝 p, localCoord (φ p) (φ q) = f (localCoord p q)

/-- Lift a pointed map through the actual Weierstrass covering, based at zero. -/
theorem pointed_lift (h : Normalized W L) {φ : Curve W → Curve W}
    (hc : Continuous φ) (h₀ : φ (infinity W) = infinity W) :
    ∃! F : C(ℂ, ℂ), F 0 = 0 ∧ project h ∘ F = φ ∘ project h := by
  let g : C(ℂ, Curve W) := ⟨φ ∘ project h, hc.comp (continuous_project h)⟩
  have he : project h 0 = g 0 := by
    change project h 0 = φ (project h 0)
    rw [project_mem h (zero_mem _), h₀]
  exact (covering h).existsUnique_continuousMap_lifts g 0 0 he

/-- Local inversion at the image point, including ramification points of
the x-coordinate and the point at infinity. -/
theorem differentiable_lift (h : Normalized W L) {φ : Curve W → Curve W}
    (hφ : HolomorphicInCharts φ) {F : C(ℂ, ℂ)} (he : project h ∘ F = φ ∘ project h) :
    Differentiable ℂ F := by
  intro z
  obtain ⟨f, hf, hg⟩ := hφ.2 (project h z)
  let k := localCoord (project h (F z)) ∘ project h
  obtain ⟨hd, hn⟩ := local_derivative h (F z)
  have hk : DifferentiableAt ℂ (k ∘ F) z := by
    have ha := hf.differentiableAt.comp z (local_derivative h z).1.hasDerivAt.differentiableAt
    apply ha.congr_of_eventuallyEq
    filter_upwards [(continuous_project h).continuousAt.tendsto.eventually hg] with w hw
    change localCoord (project h (F z)) (project h (F w)) = f (localCoord (project h z) (project h w))
    rw [show project h (F z) = _ from congrFun he z,
      show project h (F w) = _ from congrFun he w]
    exact hw
  have hi := (hd.to_localInverse hn).hasDerivAt.differentiableAt.comp z hk
  apply hi.congr_of_eventuallyEq
  exact (F.continuous.continuousAt.tendsto.eventually (hd.eventually_left_inverse hn)).mono
    fun _ e => e.symm

/-- The difference of two lifts differing by a period in the argument
takes values in a discrete subgroup of the plane. -/
theorem lift_period_difference (h : Normalized W L) {φ : Curve W → Curve W}
    {F : C(ℂ, ℂ)} (he : project h ∘ F = φ ∘ project h)
    (l : ℂ) (hl : l ∈ L.lattice) (z : ℂ) :
    F (z + l) - F z = F l - F 0 := by
  let d (w : ℂ) := F (w + l) - F w
  have hm : MapsTo d univ (L.lattice : Set ℂ) := by
    intro w _
    apply (project_eq_iff h _ _).mp
    change (project h ∘ F) w = (project h ∘ F) (w + l)
    rw [he, Function.comp_apply, Function.comp_apply, project_add h w ⟨l, hl⟩]
  have hc : Continuous d := by unfold d; fun_prop
  have hd : IsDiscrete (L.lattice : Set ℂ) :=
    isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology L.lattice))
  simpa only [d, zero_add] using
    isPreconnected_univ.constant_of_mapsTo hd hc.continuousOn hm (mem_univ z) (mem_univ 0)

/-- The derivative has compact range by reduction to a fundamental
parallelogram. Liouville makes it constant, and the base point fixes the
constant of integration. -/
theorem linear_lift (h : Normalized W L) {φ : Curve W → Curve W}
    (hφ : HolomorphicInCharts φ) {F : C(ℂ, ℂ)} (h₀ : F 0 = 0)
    (he : project h ∘ F = φ ∘ project h) :
    ∀ z : ℂ, F z = deriv F 0 * z := by
  have hf := differentiable_lift h hφ he
  have hp (z l : ℂ) (hl : l ∈ L.lattice) : deriv F (z + l) = deriv F z := by
    have eq : (fun w => F (w + l)) = fun w => F w + (F l - F 0) := by
      funext w
      rw [add_comm (F w), ← sub_eq_iff_eq_add]
      exact lift_period_difference h he l hl w
    rw [← deriv_comp_add_const, eq, deriv_add_const]
  have hb := (IsZLattice.isCompact_range_of_periodic L.lattice _
    hf.deriv.continuous hp).isBounded
  have hd (z : ℂ) : HasDerivAt (fun w => F w - deriv F 0 * w) 0 z := by
    have h' := (hf z).hasDerivAt.sub ((hasDerivAt_id' z).const_mul (deriv F 0))
    simpa only [hf.deriv.apply_eq_apply_of_bounded hb z 0, mul_one, sub_self] using! h'
  intro z
  have hz := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) z 0
  simpa only [h₀, mul_zero, sub_zero, sub_eq_zero] using hz

/-- Scalarity for *any* pointed holomorphic map. Neither an action on
periods nor compatibility with addition is required as input. -/
theorem scalar_of_holomorphic (h : Normalized W L) {φ : Curve W → Curve W}
    (hφ : HolomorphicInCharts φ) (h₀ : φ (infinity W) = infinity W) :
    ∃ α : ℂ, PreservesLattice L α ∧ ∀ z, φ (project h z) = project h (α * z) := by
  obtain ⟨F, ⟨hf, he⟩, _⟩ := pointed_lift h hφ.1 h₀
  have eq := linear_lift h hφ hf he
  refine ⟨deriv F 0, ?_, fun z => ?_⟩
  · intro l hl
    simpa only [zero_add, hf, sub_zero, eq l] using
      (project_eq_iff h (F 0) (F l)).mp (by
        change (project h ∘ F) 0 = (project h ∘ F) l
        rw [he, Function.comp_apply, Function.comp_apply, project_mem h hl,
          project_mem h (zero_mem _)])
  · rw [← eq z]
    exact (congrFun he z).symm

/-! ### Converse for constructing examples -/

/-- In the selected chart the projection is analytic, also at the poles of ℘. -/
theorem analytic_project_chart (h : Normalized W L) (z : ℂ) :
    AnalyticAt ℂ (localCoord (project h z) ∘ project h) z := by
  have hp := L.meromorphic_weierstrassP z
  have hd := L.meromorphic_derivWeierstrassP z
  have hx : MeromorphicAt (coordX ∘ project h) z := by
    apply (show MeromorphicAt (X W L) z by unfold X; fun_prop).congr
    filter_upwards [eventually_off L z] with w hw
    rw [Function.comp_apply, project_off h hw]
    rfl
  have hy : MeromorphicAt (coordY ∘ project h) z := by
    apply (show MeromorphicAt (Y W L) z by unfold Y X; fun_prop).congr
    filter_upwards [eventually_off L z] with w hw
    rw [Function.comp_apply, project_off h hw]
    rfl
  have hm : MeromorphicAt (localCoord (project h z) ∘ project h) z := by
    by_cases hz : z ∈ L.lattice
    · rw [project_mem h hz]
      exact hx.neg.div hy
    rw [project_off h hz]
    simp only [localCoord, affine, OnePoint.elim_some]
    split_ifs
    · exact hy
    · exact hx
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (hm.eventually_analyticAt.mono fun _ hw => hw.differentiableAt)
    (local_derivative h z).1.hasDerivAt.continuousAt

/-- A map intertwined with a complex multiplication is analytic in the
curve's own coordinates. The covering is open, so germ identities descend. -/
theorem holomorphic_of_intertwining (h : Normalized W L) {φ : Curve W → Curve W}
    {α : ℂ} (he : ∀ z, φ (project h z) = project h (α * z)) : HolomorphicInCharts φ := by
  refine ⟨?_, ?_⟩
  · apply ((covering h).isQuotientMap (project_surjective h)).continuous_iff.mpr
    rw [show φ ∘ project h = project h ∘ (fun z => α * z) from funext he]
    exact (continuous_project h).comp (by fun_prop)
  intro p
  obtain ⟨z, rfl⟩ := project_surjective h p
  let f := localCoord (project h z) ∘ project h
  have ha : AnalyticAt ℂ f z := analytic_project_chart h z
  have hn : deriv f z ≠ 0 := by
    rw [(local_derivative h z).1.hasDerivAt.deriv]
    exact (local_derivative h z).2
  let g := ha.hasStrictDerivAt.localInverse f _ z hn
  have hg : ∀ᶠ w in 𝓝 z, g (f w) = w := ha.hasStrictDerivAt.eventually_left_inverse hn
  let k := localCoord (project h (α * z)) ∘ project h ∘ (fun w => α * w)
  have hk : AnalyticAt ℂ k z :=
    (analytic_project_chart h (α * z)).comp (f := fun w => α * w) (by fun_prop)
  refine ⟨k ∘ g, ?_, ?_⟩
  · change AnalyticAt ℂ (k ∘ g) (f z)
    exact (analyticAt_comp_iff_of_deriv_ne_zero ha hn).mp
      (hk.congr (hg.mono fun w hw => (congrArg k hw).symm))
  · rw [← (covering h).isOpenMap.map_nhds_eq (continuous_project h).continuousAt,
      eventually_map]
    filter_upwards [hg] with w hw
    change localCoord (φ (project h z)) (φ (project h w)) = k (g (f w))
    rw [hw, he z, he w]
    rfl

/-- Descend a multiplier by choosing a preimage. The next lemma shows
independence of that choice for a lattice-preserving multiplier. -/
def scalarMap (h : Normalized W L) (α : ℂ) (p : Curve W) : Curve W :=
  project h (α * Function.surjInv (project_surjective h) p)

theorem scalarMap_project (h : Normalized W L) {α : ℂ} (ha : PreservesLattice L α) (z : ℂ) :
    scalarMap h α (project h z) = project h (α * z) := by
  rw [scalarMap, project_eq_iff, ← mul_sub]
  exact ha _ ((project_eq_iff h _ _).mp (Function.surjInv_eq (project_surjective h) _))

end CmPeriodsRidout.CurveBridge
