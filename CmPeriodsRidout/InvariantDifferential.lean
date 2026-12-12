import CmPeriodsRidout.CurveCover
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Weierstrass invariant differential and its integral

For the equation F = y² + a₁xy + a₃y − x³ − a₂x² − a₄x − a₆ = 0,
ω is dx/F_y, or dy/(−F_x) where F_y vanishes. At O its value is
d(−x/y). We use the indicated coordinate at the point of evaluation,
holding the choice of coordinate fixed during differentiation.
-/

noncomputable section
namespace CmPeriodsRidout.CurveBridge

open Filter Set Topology MeasureTheory QuadraticPi.LemniscateDifferential

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

def Fy (W : WeierstrassCurve ℂ) (x y : ℂ) : ℂ := 2 * y + W.a₁ * x + W.a₃

def negFx (W : WeierstrassCurve ℂ) (x y : ℂ) : ℂ :=
  3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y

def coordX (p : Curve W) : ℂ := p.val.elim 0 Prod.fst
def coordY (p : Curve W) : ℂ := p.val.elim 0 Prod.snd
def parameter (p : Curve W) : ℂ := -coordX p / coordY p

open Classical in
def localCoord (p : Curve W) : Curve W → ℂ :=
  p.val.elim parameter fun q => if Fy W q.1 q.2 = 0 then coordY else coordX

open Classical in
def denominator (p : Curve W) : ℂ :=
  p.val.elim 1 fun q => if Fy W q.1 q.2 = 0 then negFx W q.1 q.2 else Fy W q.1 q.2

/-- The invariant form on a tangent vector given in the selected coordinate. -/
def omega (p : Curve W) (v : ℂ) : ℂ := v / denominator p

/-- The actual meromorphic coordinates have leading terms u⁻² and −u⁻³.
Their quotient extends through every lattice point, with derivative one. -/
theorem parameter_derivative (h : Normalized W L) {z : ℂ} (hz : z ∈ L.lattice) :
    HasStrictDerivAt (parameter ∘ project h) 1 z := by
  let u := fun w : ℂ => w - z
  let a := fun w => 1 + u w ^ 2 * (L.weierstrassPExcept z w - 1 / z ^ 2 - shift W)
  let b := fun w => -1 + u w ^ 3 * L.derivWeierstrassPExcept z w / 2 -
    (W.a₁ * u w * a w + W.a₃ * u w ^ 3) / 2
  have hu : AnalyticAt ℂ u z := by unfold u; fun_prop
  have ha : AnalyticAt ℂ a z := by
    have := L.analyticAt_weierstrassPExcept z
    unfold a
    fun_prop
  have hb : AnalyticAt ℂ b z := by
    have := L.analyticAt_derivWeierstrassPExcept z
    unfold b
    fun_prop
  have ha₀ : a z = 1 := by simp [a, u]
  have hb₀ : b z = -1 := by simp [b, u]
  let g := fun w => -a w / b w
  have hg : AnalyticAt ℂ g z := ha.neg.div hb (by simp [hb₀])
  have he : parameter ∘ project h =ᶠ[𝓝 z] fun w => u w * g w := by
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z] with w hw
    by_cases h0 : w = z
    · rw [h0, Function.comp_apply, project_mem h hz]
      simp only [u, sub_self, zero_mul]
      change -(0 : ℂ) / 0 = 0
      simp
    have hn : w ∉ L.lattice := fun hm => hw ⟨hm, h0⟩
    have hu₀ : u w ≠ 0 := sub_ne_zero.mpr h0
    have hax : a w = u w ^ 2 * X W L w := by
      unfold a X
      rw [← L.weierstrassPExcept_add ⟨z, hz⟩ w]
      change 1 + u w ^ 2 * _ = u w ^ 2 * (L.weierstrassPExcept z w +
        (1 / u w ^ 2 - 1 / z ^ 2) - shift W)
      field_simp
      ring
    have hby : b w = u w ^ 3 * Y W L w := by
      unfold b Y
      rw [hax, ← L.derivWeierstrassPExcept_sub ⟨z, hz⟩ w]
      change _ = u w ^ 3 * ((L.derivWeierstrassPExcept z w - 2 / u w ^ 3) / 2 - _)
      field_simp
      ring
    rw [Function.comp_apply, project_off h hn]
    change -X W L w / Y W L w = u w * (-a w / b w)
    rw [hax, hby, ← mul_div_assoc, show u w * -(u w ^ 2 * X W L w) =
      u w ^ 3 * -X W L w by ring, mul_div_mul_left _ _ (pow_ne_zero 3 hu₀)]
  have hd : HasDerivAt (parameter ∘ project h) 1 z := by
    have hd := ((hasDerivAt_id' z).sub_const z).mul hg.differentiableAt.hasDerivAt
    apply HasDerivAt.congr_of_eventuallyEq _ he
    simpa only [sub_self, zero_mul, one_mul, add_zero, show g z = 1 by simp [g, ha₀, hb₀]]
      using! hd
  rw [← hd.deriv]
  exact ((hu.fun_mul hg).congr he.symm).hasStrictDerivAt

theorem xy_derivatives (h : Normalized W L) {z : ℂ} (hz : z ∉ L.lattice) :
    HasStrictDerivAt (coordX ∘ project h) (Fy W (X W L z) (Y W L z)) z ∧
    HasStrictDerivAt (coordY ∘ project h) (negFx W (X W L z) (Y W L z)) z := by
  have ax : AnalyticAt ℂ (X W L) z :=
    (L.analyticOnNhd_weierstrassP z hz).fun_sub analyticAt_const
  have ay : AnalyticAt ℂ (Y W L) z := by
    have := L.analyticOnNhd_derivWeierstrassP z hz
    unfold Y
    fun_prop
  have ex : coordX ∘ project h =ᶠ[𝓝 z] X W L := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    rw [Function.comp_apply, project_off h hw]
    rfl
  have ey : coordY ∘ project h =ᶠ[𝓝 z] Y W L := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    rw [Function.comp_apply, project_off h hw]
    rfl
  have dx : HasDerivAt (X W L) (L.derivWeierstrassP z) z := by
    simpa only [L.deriv_weierstrassP] using!
      (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt.sub_const (shift W)
  have dy := (hasDerivAt_half_derivWeierstrassP L z hz).sub
    (((dx.const_mul W.a₁).add_const W.a₃).div_const 2)
  constructor
  · have e : Fy W (X W L z) (Y W L z) = L.derivWeierstrassP z := by unfold Fy Y; ring
    rw [e, ← (dx.congr_of_eventuallyEq ex).deriv]
    exact (ax.congr ex.symm).hasStrictDerivAt
  · have e : negFx W (X W L z) (Y W L z) =
        3 * L.weierstrassP z ^ 2 - L.g₂ / 4 - W.a₁ * L.derivWeierstrassP z / 2 := by
      rw [h.g₂]
      unfold negFx Y X shortA shift
      ring
    rw [e, ← (dy.congr_of_eventuallyEq ey).deriv]
    exact (ay.congr ey.symm).hasStrictDerivAt

theorem local_derivative (h : Normalized W L) (z : ℂ) :
    HasStrictDerivAt (localCoord (project h z) ∘ project h) (denominator (project h z)) z ∧
      denominator (project h z) ≠ 0 := by
  classical
  by_cases hz : z ∈ L.lattice
  · rw [project_mem h hz]
    exact ⟨parameter_derivative h hz, one_ne_zero⟩
  obtain ⟨hx, hy⟩ := xy_derivatives h hz
  rw [project_off h hz]
  simp only [localCoord, denominator, affine, OnePoint.elim_some]
  split_ifs with h0
  · refine ⟨hy, ?_⟩
    have h1 : L.derivWeierstrassP z = 0 := by
      unfold Fy Y at h0
      linear_combination h0
    have he : negFx W (X W L z) (Y W L z) = 3 * L.weierstrassP z ^ 2 - L.g₂ / 4 := by
      rw [h.g₂]
      unfold negFx Y X shortA shift
      rw [h1]
      ring
    rw [he]
    exact wp_regular L hz h1
  · exact ⟨hx, h0⟩

/-- Endpoint 2, including two-torsion and the point at infinity. -/
theorem pullback_omega (h : Normalized W L) (z v : ℂ) :
    omega (project h z) (deriv (localCoord (project h z) ∘ project h) z * v) = v := by
  obtain ⟨hd, hn⟩ := local_derivative h z
  rw [omega, hd.hasDerivAt.deriv, mul_div_cancel_left₀ _ hn]


/-- The density of the line integral. Neither this nor admissibility mentions a lift. -/
def density (γ : C(ℝ, Curve W)) (t : ℝ) : ℂ :=
  omega (γ t) (deriv (localCoord (γ t) ∘ γ) t)

def integral (γ : C(ℝ, Curve W)) : ℂ := ∫ t in (0 : ℝ)..1, density γ t

/-- Finite subdivisions into differentiable open arcs with integrable density.
Corners, including a corner at the base point, are allowed. -/
inductive Admissible (γ : C(ℝ, Curve W)) : ℝ → ℝ → Prop
  | arc {a b : ℝ} (hab : a ≤ b)
      (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (localCoord (γ t) ∘ γ) t)
      (hi : IntervalIntegrable (density γ) volume a b) : Admissible γ a b
  | join {a b c : ℝ} : Admissible γ a b → Admissible γ b c → Admissible γ a c

theorem Admissible.integrable {γ : C(ℝ, Curve W)} {a b : ℝ} (ha : Admissible γ a b) :
    IntervalIntegrable (density γ) volume a b := by
  induction ha with
  | arc _ _ hi => exact hi
  | join _ _ h₁ h₂ => exact h₁.trans h₂

theorem lift_derivative (h : Normalized W L) {γ : C(ℝ, Curve W)} {u : C(ℝ, ℂ)}
    (hu : project h ∘ u = γ) {t : ℝ} (hd : DifferentiableAt ℝ (localCoord (γ t) ∘ γ) t) :
    HasDerivAt u (density γ t) t := by
  have he : γ t = project h (u t) := (congrFun hu t).symm
  let f := localCoord (γ t) ∘ project h
  have hf : HasStrictDerivAt f (denominator (γ t)) (u t) := by
    unfold f
    rw [he]
    exact (local_derivative h _).1
  have hn : denominator (γ t) ≠ 0 := he.symm ▸ (local_derivative h (u t)).2
  have hg := (hf.to_localInverse hn).hasDerivAt
  have hc : f ∘ u = localCoord (γ t) ∘ γ := by
    unfold f
    rw [Function.comp_assoc, hu]
  have hi := hg.comp t (show HasDerivAt (f ∘ u) (deriv (localCoord (γ t) ∘ γ) t) t by
    rw [hc]; exact hd.hasDerivAt)
  rw [density, omega, div_eq_mul_inv, mul_comm]
  apply hi.congr_of_eventuallyEq
  exact ((u.continuous.continuousAt.tendsto.eventually (hf.eventually_left_inverse hn)).mono
    fun _ e => e.symm)

theorem integral_arc (h : Normalized W L) {γ : C(ℝ, Curve W)} {u : C(ℝ, ℂ)}
    (hu : project h ∘ u = γ) {a b : ℝ} (ha : Admissible γ a b) :
    (∫ t in a..b, density γ t) = u b - u a := by
  induction ha with
  | arc hab hd hi =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab u.continuous.continuousOn
      (fun t ht => lift_derivative h hu (hd t ht)) hi
  | join hab hbc ih₁ ih₂ =>
    rw [← intervalIntegral.integral_add_adjacent_intervals hab.integrable hbc.integrable, ih₁, ih₂]
    abel

/-- A curve integral equals the displacement of *any* continuous lift. -/
theorem integral_eq_displacement (h : Normalized W L) {γ : C(ℝ, Curve W)} {u : C(ℝ, ℂ)}
    (hu : project h ∘ u = γ) (ha : Admissible γ 0 1) :
    integral γ = u 1 - u 0 := integral_arc h hu ha

theorem line_arc (h : Normalized W L) (z d : ℂ) :
    Admissible (tracePath h (line z d)) 0 1 ∧ integral (tracePath h (line z d)) = d := by
  let γ := tracePath h (line z d)
  have hd (t : ℝ) : HasDerivAt (localCoord (γ t) ∘ γ) (denominator (γ t) * d) t := by
    have ht : HasDerivAt (line z d) d t := by
      simpa [line] using! (((hasDerivAt_id' t).ofReal_comp).mul_const d).const_add z
    exact (local_derivative h (line z d t)).1.hasDerivAt.comp t ht
  have he : density γ = fun _ => d := by
    funext t
    rw [density, omega, (hd t).deriv]
    exact mul_div_cancel_left₀ _ (local_derivative h (line z d t)).2
  have ha : Admissible γ 0 1 :=
    .arc zero_le_one (fun t _ => (hd t).differentiableAt) (by rw [he]; exact intervalIntegrable_const)
  exact ⟨ha, (integral_eq_displacement h (u := line z d) rfl ha).trans (line_displacement z d)⟩

/-- Closed cycles specified on the curve, with no chosen parametrization upstairs. -/
def periods (W : WeierstrassCurve ℂ) : Set ℂ :=
  {d | ∃ γ : C(ℝ, Curve W), γ 0 = γ 1 ∧ Admissible γ 0 1 ∧ integral γ = d}

theorem closed_cycle (h : Normalized W L) {γ : C(ℝ, Curve W)}
    (hc : γ 0 = γ 1) (ha : Admissible γ 0 1) :
    (∃ u : C(ℝ, ℂ), project h ∘ u = γ ∧ integral γ = u 1 - u 0) ∧
      integral γ ∈ L.lattice := by
  obtain ⟨z, hz⟩ := project_surjective h (γ 0)
  obtain ⟨u, ⟨_, hu⟩, _⟩ := lift_existsUnique h γ z hz
  have hi := integral_eq_displacement h hu ha
  exact ⟨⟨u, hu, hi⟩, hi.symm ▸ (closed_iff h hu).mp hc⟩

theorem periods_eq_lattice (h : Normalized W L) : periods W = (L.lattice : Set ℂ) := by
  ext d
  constructor
  · rintro ⟨γ, hc, ha, rfl⟩
    exact (closed_cycle h hc ha).2
  · intro hd
    refine ⟨tracePath h (line 0 d), (closed_iff h (u := line 0 d) rfl).mpr ?_, line_arc h 0 d⟩
    rwa [line_displacement]

end CmPeriodsRidout.CurveBridge
