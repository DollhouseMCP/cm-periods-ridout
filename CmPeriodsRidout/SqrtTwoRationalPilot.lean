import CmPeriodsRidout.SqrtTwoRectangle
import QuadraticPi.EllipticInvariantScale
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# The real oval of y² = x³ − 4x² + 2x

We first compute the form on a projective parametrization, independently of
uniformization. To construct a normalized period pair, split the fourth
Eisenstein sum into the two cosets of √(-2) times the unit rectangle.
The real lift of the circuit then detects *all* real complex-cycle periods.
-/

noncomputable section
namespace CmPeriodsRidout.CurveBridge.SqrtTwo

open Filter Set Topology MeasureTheory Real QuadraticPi
open EllipticLatticeScale EllipticInvariantScale
open scoped OnePoint ComplexConjugate

def E : WeierstrassCurve ℚ := ⟨0, -4, 0, 2, 0⟩

theorem discriminant : E.Δ = 512 := by
  norm_num [E, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem elliptic : E.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [discriminant]; norm_num)⟩

abbrev W := E.map (algebraMap ℚ ℂ)

theorem coefficients : W.a₁ = 0 ∧ W.a₂ = -4 ∧ W.a₃ = 0 ∧ W.a₄ = 2 ∧ W.a₆ = 0 := by
  norm_num [W, E, WeierstrassCurve.map]

theorem equation (x y : ℂ) :
    W.toAffine.Equation x y ↔ y ^ 2 = x ^ 3 - 4 * x ^ 2 + 2 * x := by
  obtain ⟨a,b,c,d,e⟩ := coefficients
  rw [WeierstrassCurve.Affine.equation_iff, a, b, c, d, e]
  simp [sub_eq_add_neg]

def r : ℝ := 2 + √2
def k : ℝ := √2 - 1

theorem r_pos : 0 < r := by unfold r; positivity

theorem roots (x : ℝ) :
    x ^ 3 - 4 * x ^ 2 + 2 * x = x * (x - r) * (x - (2 - √2)) := by
  unfold r
  linear_combination x * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem largest_root : IsGreatest {x : ℝ | x ^ 3 - 4 * x ^ 2 + 2 * x = 0} r := by
  refine ⟨by simp [roots], ?_⟩
  intro x hx
  simp only [mem_ofPred_eq, roots, mul_eq_zero, sub_eq_zero] at hx
  rcases hx with (rfl | rfl) | rfl
  · exact r_pos.le
  · exact le_rfl
  · unfold r; linarith [Real.sqrt_nonneg 2]

theorem modulus : r * k ^ 2 = 2 - √2 := by
  unfold r k
  linear_combination √2 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

def radical (t : ℝ) := √(1 - k ^ 2 * sin t ^ 2)

theorem radicand_pos (t : ℝ) : 0 < 1 - k ^ 2 * sin t ^ 2 := by
  have hh : k ^ 2 < 1 := by
    unfold k
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h : sin t ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)]
  nlinarith [mul_le_of_le_one_right (sq_nonneg k) h]

theorem radical_pos (t : ℝ) : 0 < radical t := sqrt_pos.mpr (radicand_pos t)

theorem radical_sq (t : ℝ) : radical t ^ 2 = 1 - k ^ 2 * sin t ^ 2 :=
  sq_sqrt (radicand_pos t).le

def ordinate (t : ℝ) := -(r * √r) * cos t * radical t

/-- Homogeneous coordinates in the ordinary projective plane. -/
def triple (t : ℝ) : ℝ × ℝ × ℝ := (r * sin t, ordinate t, sin t ^ 3)

theorem triple_neg (t : ℝ) : triple (t + π) = -triple t := by
  simp [triple, ordinate, radical, sin_add_pi, cos_add_pi]
  ring

theorem triple_ne_zero (t : ℝ) : triple t ≠ 0 := by
  have hr := r_pos.ne'
  have hs := (sqrt_pos.mpr r_pos).ne'
  have hd := (radical_pos t).ne'
  intro he
  have h := congrArg Prod.fst he
  have g := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he
  simp [triple, hr] at h
  simp [triple, ordinate, hr, hs, hd] at g
  have := sin_sq_add_cos_sq t
  simp [h, g] at this

theorem numerator_sq (t : ℝ) :
    ordinate t ^ 2 = r ^ 3 - 4 * r ^ 2 * sin t ^ 2 + 2 * r * sin t ^ 4 := by
  unfold ordinate
  rw [mul_pow, mul_pow, neg_sq, mul_pow, sq_sqrt r_pos.le, radical_sq,
    show cos t ^ 2 = 1 - sin t ^ 2 by linarith [sin_sq_add_cos_sq t]]
  have h₁ : r + r * k ^ 2 = 4 := by rw [modulus]; unfold r; ring
  have h₂ : r * (r * k ^ 2) = 2 := by
    rw [modulus]; unfold r
    linear_combination -Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  linear_combination -r ^ 2 * sin t ^ 2 * h₁ + r * sin t ^ 4 * h₂

theorem homogeneous_equation (t : ℝ) :
    let (x,y,z) := triple t
    y ^ 2 * z = x ^ 3 - 4 * x ^ 2 * z + 2 * x * z ^ 2 := by
  dsimp only [triple]
  rw [numerator_sq]
  ring

def xCoord (t : ℝ) := r / sin t ^ 2
def yCoord (t : ℝ) := ordinate t / sin t ^ 3

theorem affine_equation (t : ℝ) (h : sin t ≠ 0) :
    W.toAffine.Equation (xCoord t) (yCoord t) := by
  rw [equation]
  norm_cast
  unfold xCoord yCoord
  rw [div_pow, numerator_sq]
  field_simp

open Classical in
def point (t : ℝ) : Curve W :=
  if h : sin t = 0 then infinity W else affine W _ _ (affine_equation t h)

theorem at_pole {t : ℝ} (h : sin t = 0) : point t = infinity W := by
  simp [point, h]

theorem off_pole {t : ℝ} (h : sin t ≠ 0) :
    point t = affine W _ _ (affine_equation t h) := by simp [point, h]

theorem point_periodic : Function.Periodic point π := by
  intro t
  by_cases h : sin t = 0
  · rw [at_pole h, at_pole (by simp [h])]
  rw [off_pole h, off_pole (by simp [h])]
  apply Subtype.ext
  simp [affine, xCoord, yCoord, ordinate, radical]
  rw [show (-Complex.sin ↑t) ^ 3 = -(Complex.sin ↑t ^ 3) by ring, div_neg, neg_div]

def speed (t : ℝ) := 1 / (√r * radical t)

theorem speed_pos (t : ℝ) : 0 < speed t :=
  one_div_pos.mpr (mul_pos (sqrt_pos.mpr r_pos) (radical_pos t))

theorem continuous_speed : Continuous speed := by
  exact continuous_const.div (continuous_const.mul (by unfold radical; fun_prop))
    (fun t => (mul_pos (sqrt_pos.mpr r_pos) (radical_pos t)).ne')

/-! ### Constructing the normalized lattice from the two cosets -/

open Rectangle

def unitPair := pair (s := 1) one_pos
def half : ℂ := tau / 2
def e : ℂ := unitPair.weierstrassP half

theorem half_off : half ∉ unitPair.lattice := by
  simpa [unitPair, pair, half] using unitPair.ω₂_div_two_notMem_lattice

private theorem tau_ne : tau ≠ 0 := by
  intro h
  have := tau_im
  simp [h] at this

/-- Multiplication by τ on the left copy, followed by translation by 1 on
the right copy. -/
def cosets : unitPair.lattice ⊕ unitPair.lattice → unitPair.lattice
  | .inl z => ⟨tau * z, cm one_pos z z.property⟩
  | .inr z => ⟨tau * z + 1, unitPair.lattice.add_mem (cm one_pos z z.property)
      (by simpa [unitPair, pair] using unitPair.ω₁_mem_lattice)⟩

private theorem cosets_right (z : unitPair.lattice) :
    (cosets (.inr z) : ℂ) = tau * (z - half) := by
  change tau * (z : ℂ) + 1 = tau * (z - tau / 2)
  linear_combination tau_sq / 2

private theorem cosets_disjoint (z w : unitPair.lattice) : cosets (.inl z) ≠ cosets (.inr w) := by
  intro h
  have h' : tau * (z : ℂ) = tau * (w - half) :=
    (congrArg Subtype.val h).trans (cosets_right w)
  have h'' := mul_left_cancel₀ tau_ne h'
  apply half_off
  rw [show half = (w : ℂ) - z by rw [h'']; abel]
  exact unitPair.lattice.sub_mem w.property z.property

private theorem cosets_bijective : Function.Bijective cosets := by
  constructor
  · rintro (z|z) (w|w) h
    · exact congrArg Sum.inl (Subtype.ext (mul_left_cancel₀ tau_ne (congrArg Subtype.val h)))
    · exact (cosets_disjoint z w h).elim
    · exact (cosets_disjoint w z h.symm).elim
    · have h' := congrArg Subtype.val h
      rw [cosets_right, cosets_right] at h'
      exact congrArg Sum.inr (Subtype.ext (sub_left_inj.mp (mul_left_cancel₀ tau_ne h')))
  · rintro ⟨z,hz⟩
    obtain ⟨m,n,rfl⟩ := PeriodPair.mem_lattice.mp hz
    let a := -(m / 2)
    let w : unitPair.lattice := ⟨(n : ℂ) * unitPair.ω₁ + (a : ℂ) * unitPair.ω₂,
      PeriodPair.mem_lattice.mpr ⟨n, a, rfl⟩⟩
    have he : m = -2 * a ∨ m = -2 * a + 1 := by unfold a; omega
    rcases he with he | he
    · refine ⟨.inl w, Subtype.ext ?_⟩
      simp only [cosets, w, unitPair, pair, Complex.ofReal_one, mul_one]
      rw [he]
      push_cast
      linear_combination (a : ℂ) * tau_sq
    · refine ⟨.inr w, Subtype.ext ?_⟩
      simp only [cosets, w, unitPair, pair, Complex.ofReal_one, mul_one]
      rw [he]
      push_cast
      linear_combination (a : ℂ) * tau_sq

/-- Reindex the absolutely summable fourth powers along the even and odd
real coordinates of the rectangle. -/
theorem fourth_sum : unitPair.sumInvPow half 4 = 3 * unitPair.G 4 := by
  let f := fun z : unitPair.lattice => ((z : ℂ) ^ 4)⁻¹
  have hg : HasSum f (unitPair.G 4) := by
    simpa [f] using unitPair.hasSum_sumInvPow 0 (r := 4) (by norm_num)
  have ht : tau ^ 4 = 4 := by rw [show 4 = 2 * 2 by rfl, pow_mul, tau_sq]; norm_num
  have h : HasSum (f ∘ cosets) (unitPair.G 4 / 4 + unitPair.sumInvPow half 4 / 4) := by
    apply HasSum.sum
    · convert hg.div_const 4 using 1
      funext z
      change ((tau * (z : ℂ)) ^ 4)⁻¹ = ((z : ℂ) ^ 4)⁻¹ / 4
      rw [mul_pow, ht, mul_inv_rev, div_eq_mul_inv]
    · convert (unitPair.hasSum_sumInvPow half (r := 4) (by norm_num)).div_const 4 using 1
      funext z
      simp only [Function.comp_apply, f, cosets_right, mul_pow, ht, mul_inv_rev, div_eq_mul_inv]
  have h' : HasSum (f ∘ cosets) (unitPair.G 4) :=
    (Equiv.ofBijective cosets cosets_bijective).hasSum_iff.mpr hg
  linear_combination 4 * h.unique h'

theorem half_invariants :
    e ≠ 0 ∧ unitPair.g₂ = 15 / 2 * e ^ 2 ∧ unitPair.g₃ = -(7 / 2) * e ^ 3 := by
  have hd : unitPair.derivWeierstrassP half = 0 := by
    have h := unitPair.derivWeierstrassP_add_coe (-half)
      ⟨unitPair.ω₂, unitPair.ω₂_mem_lattice⟩
    rw [show -half + (↑(⟨unitPair.ω₂, unitPair.ω₂_mem_lattice⟩ : unitPair.lattice) : ℂ) =
      half by simp [half, unitPair, pair]; ring, unitPair.derivWeierstrassP_neg] at h
    linear_combination h / 2
  have h₂ : unitPair.g₂ = 15 / 2 * e ^ 2 := by
    have h := unitPair.deriv_derivWeierstrassPExcept_self half
    rw [unitPair.derivWeierstrassPExcept_of_notMem _ half_off,
      LemniscateDifferential.deriv_derivWeierstrassP _ _ half_off, fourth_sum,
      PeriodPair.g₂] at h
    unfold PeriodPair.g₂ e
    linear_combination -5 / 4 * h
  refine ⟨?_, h₂, ?_⟩
  · intro h
    apply wp_regular unitPair half_off hd
    change 3 * e ^ 2 - unitPair.g₂ / 4 = 0
    rw [h₂,h]; norm_num
  · have h := unitPair.derivWeierstrassP_sq _ half_off
    rw [hd, h₂] at h
    unfold e at h ⊢
    linear_combination h

theorem normalized_iff (L : PeriodPair) :
    Normalized W L ↔ L.g₂ = 40 / 3 ∧ L.g₃ = 224 / 27 := by
  obtain ⟨a,b,c,d,f⟩ := coefficients
  have h₂ : -4 * shortA W = 40 / 3 := by rw [shortA, shift, a,b,c,d]; norm_num
  have h₃ : -4 * shortB W = 224 / 27 := by rw [shortB, shortA, shift, a,b,c,d,f]; norm_num
  rw [← h₂, ← h₃]
  exact ⟨fun h => ⟨h.g₂,h.g₃⟩, fun h => ⟨h.1,h.2⟩⟩

theorem normalized_scale {s : ℂ} (hs : s ≠ 0) (h : s ^ 2 = -3 * e / 4) :
    Normalized W (scale unitPair s hs) := by
  obtain ⟨_,h₂,h₃⟩ := half_invariants
  rw [normalized_iff, g2_scale_eq_iff, g3_scale_eq_iff, h₂,h₃,
    show s ^ 4 = (s ^ 2) ^ 2 by ring, show s ^ 6 = (s ^ 2) ^ 3 by ring, h]
  constructor <;> ring

theorem e_real : (e.re : ℂ) = e := by
  have hc : conj e = e := by
    unfold e
    conv_rhs => rw [← unitPair.weierstrassP_neg]
    rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, Complex.conj_tsum]
    unfold unitPair
    conv_rhs => rw [← (conjugation one_pos).tsum_eq]
    apply tsum_congr
    intro w
    simp [conjugation, half, tau, map_ofNat, neg_div]
  exact Complex.ext rfl (by simp [Complex.conj_eq_iff_im.mp hc])

theorem exists_scale : ∃ s : ℂ, s ≠ 0 ∧ s ^ 2 = -3 * e / 4 := by
  let a := -3 * e.re / 4
  have ha : (a : ℂ) = -3 * e / 4 := by simp [a, e_real]
  suffices ∃ s : ℂ, s ^ 2 = (a : ℂ) by
    obtain ⟨s,hs⟩ := this
    rw [ha] at hs
    refine ⟨s, ?_, hs⟩
    rintro rfl
    apply half_invariants.1
    linear_combination 4 / 3 * hs
  rcases le_total 0 a with h | h
  · exact ⟨√a, by rw [← Complex.ofReal_pow, sq_sqrt h]⟩
  · exact ⟨Complex.I * ↑(√(-a)), by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, sq_sqrt (neg_nonneg.mpr h)]
      simp⟩

/-! ### The differential in the three bridge coordinates -/

theorem continuous_point : Continuous point := by
  apply continuous_induced_rng.mpr
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases h : sin t = 0
  · rw [ContinuousAt, Function.comp_apply, at_pole h]
    change Tendsto _ _ (𝓝 (∞ : OnePoint (ℂ × ℂ)))
    apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
    intro K hK
    obtain ⟨b,hb⟩ := (hK.2.image (show Continuous (fun q : ℂ × ℂ => q.1.re) by
      fun_prop)).bddAbove
    have hsmall : ∀ᶠ u in 𝓝 t, b * sin u ^ 2 < r :=
      (show Continuous (fun u => b * sin u ^ 2) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa [h] using r_pos))
    filter_upwards [hsmall] with u hu
    rw [Function.comp_apply]
    by_cases h' : sin u = 0
    · rw [at_pole h']; exact Or.inr rfl
    rw [off_pole h']
    refine Or.inl ⟨(↑(xCoord u), ↑(yCoord u)), ?_, rfl⟩
    intro hm
    exact ((lt_div_iff₀ (sq_pos_of_ne_zero h')).mpr hu).not_ge (hb (mem_image_of_mem _ hm))
  have hx : ContinuousAt (fun u => (xCoord u : ℂ)) t := by
    unfold xCoord; fun_prop (disch := positivity)
  have hy : ContinuousAt (fun u => (yCoord u : ℂ)) t := by
    unfold yCoord ordinate radical; fun_prop (disch := positivity)
  apply (OnePoint.continuous_coe.continuousAt.comp (hx.prodMk_nhds hy)).congr_of_eventuallyEq
  filter_upwards [continuous_sin.continuousAt.eventually_ne h] with u hu
  rw [Function.comp_apply, off_pole hu]
  rfl

theorem smooth_radical (n : ℕ) : ContDiff ℝ n radical :=
  (show ContDiff ℝ n (fun t => 1 - k ^ 2 * sin t ^ 2) by fun_prop).sqrt
    (fun t => (radicand_pos t).ne')

theorem smooth_speed (n : ℕ) : ContDiff ℝ n speed :=
  contDiff_const.div (contDiff_const.mul (smooth_radical n))
    (fun t => (mul_pos (sqrt_pos.mpr r_pos) (radical_pos t)).ne')

private theorem radical_diff (t : ℝ) : DifferentiableAt ℝ radical t :=
  (smooth_radical 1).differentiable (by simp) t

private theorem derivative_x {t : ℝ} (h : sin t ≠ 0) :
    HasDerivAt xCoord (2 * yCoord t * speed t) t := by
  have hd := (radical_pos t).ne'
  have hr := (sqrt_pos.mpr r_pos).ne'
  convert (hasDerivAt_const t r).fun_div ((hasDerivAt_sin t).fun_pow 2)
    (pow_ne_zero 2 h) using 1
  · rfl
  unfold yCoord ordinate speed
  norm_num
  field_simp

private theorem derivative_y {t : ℝ} (h : sin t ≠ 0) (hc : cos t = 0) :
    HasDerivAt yCoord ((3 * xCoord t ^ 2 - 8 * xCoord t + 2) * speed t) t := by
  have hs : sin t ^ 2 = 1 := by simpa [hc] using sin_sq_add_cos_sq t
  have hd := (radical_pos t).ne'
  have hr := (sqrt_pos.mpr r_pos).ne'
  have hp := (((hasDerivAt_cos t).const_mul (-(r * √r))).fun_mul
    (radical_diff t).hasDerivAt).fun_div ((hasDerivAt_sin t).fun_pow 3) (pow_ne_zero 3 h)
  convert hp using 1
  · rfl
  simp only [hc, mul_zero, zero_mul, add_zero, sub_zero, xCoord, hs, div_one, speed]
  have hh : r ^ 2 * radical t ^ 2 = 3 * r ^ 2 - 8 * r + 2 := by
    rw [radical_sq, hs, mul_one]
    have h₁ : r + r * k ^ 2 = 4 := by rw [modulus]; unfold r; ring
    have h₂ : r * (r * k ^ 2) = 2 := by
      rw [modulus]; unfold r
      linear_combination -Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    linear_combination -2 * r * h₁ + h₂
  rw [← hh]
  field_simp
  rw [sq_sqrt r_pos.le, hs, mul_one, sq]

private theorem parameter_point (t : ℝ) :
    parameter (point t) = ↑(sin t / (√r * cos t * radical t)) := by
  by_cases h : sin t = 0
  · rw [at_pole h]
    change -(0 : ℂ) / 0 = _
    simp [h]
  rw [off_pole h]
  change -(xCoord t : ℂ) / (yCoord t : ℂ) = _
  norm_cast
  unfold xCoord yCoord ordinate
  by_cases hc : cos t = 0
  · simp [hc]
  have hr := r_pos.ne'
  have hd := (radical_pos t).ne'
  have hp := (sqrt_pos.mpr r_pos).ne'
  field_simp

private theorem derivative_parameter {t : ℝ} (h : sin t = 0) :
    HasDerivAt (parameter ∘ point) (speed t : ℂ) t := by
  have hc : cos t ≠ 0 := by
    intro h'
    have := sin_sq_add_cos_sq t
    simp [h,h'] at this
  have hr := (sqrt_pos.mpr r_pos).ne'
  have hd := (radical_pos t).ne'
  rw [show parameter ∘ point = fun u => (↑(sin u / (√r * cos u * radical u)) : ℂ)
    from funext parameter_point]
  have hg := ((hasDerivAt_cos t).const_mul (√r)).fun_mul (radical_diff t).hasDerivAt
  convert ((hasDerivAt_sin t).fun_div hg (by exact mul_ne_zero (mul_ne_zero hr hc) hd)).ofReal_comp
    using 1
  simp only [h, zero_mul, sub_zero]
  congr 1
  unfold speed
  field_simp

/-- A single formula in the chart chosen at the point of evaluation.
At the branch point the coordinate is y. At infinity it is −x/y. -/
theorem chart_derivative (t : ℝ) :
    HasDerivAt (localCoord (point t) ∘ point) (denominator (point t) * ↑(speed t)) t ∧
    denominator (point t) ≠ 0 := by
  classical
  obtain ⟨a,b,c,d,_⟩ := coefficients
  by_cases h : sin t = 0
  · rw [at_pole h]
    change HasDerivAt (parameter ∘ point) (1 * (speed t : ℂ)) t ∧ (1 : ℂ) ≠ 0
    rw [one_mul]
    exact ⟨derivative_parameter h, one_ne_zero⟩
  rw [off_pole h]
  simp only [localCoord, denominator, affine, OnePoint.elim_some, Fy, a, c, zero_mul, add_zero]
  split_ifs with hy
  · have hc : cos t = 0 := by
      have hy' : yCoord t = 0 := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left (by norm_num))
      simpa [yCoord, ordinate, h, r_pos.ne', (sqrt_pos.mpr r_pos).ne',
        (radical_pos t).ne'] using hy'
    have hs : sin t ^ 2 = 1 := by simpa [hc] using sin_sq_add_cos_sq t
    have he : negFx W (xCoord t) (yCoord t) = ↑(3 * xCoord t ^ 2 - 8 * xCoord t + 2 : ℝ) := by
      rw [negFx,a,b,d]
      push_cast
      ring
    rw [he, ← Complex.ofReal_mul]
    constructor
    · apply (derivative_y h hc).ofReal_comp.congr_of_eventuallyEq
      filter_upwards [continuous_sin.continuousAt.eventually_ne h] with u hu
      rw [Function.comp_apply, off_pole hu]; rfl
    · rw [Ne, Complex.ofReal_eq_zero, xCoord, hs, div_one]
      unfold r
      nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · refine ⟨?_, hy⟩
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    apply (derivative_x h).ofReal_comp.congr_of_eventuallyEq
    filter_upwards [continuous_sin.continuousAt.eventually_ne h] with u hu
    rw [Function.comp_apply, off_pole hu]; rfl

def circuit : C(ℝ, Curve W) := ⟨point, continuous_point⟩

theorem pullback (t : ℝ) :
    density circuit t = ↑(1 / (√r * √(1 - k ^ 2 * sin t ^ 2))) := by
  exact (congrArg (fun v => v / denominator (point t)) (chart_derivative t).1.deriv).trans
    (mul_div_cancel_left₀ _ (chart_derivative t).2)

/-! ### The finite integral and its reparametrization on [0,1] -/

def K (m : ℝ) := ∫ t in (0 : ℝ)..π / 2, 1 / √(1 - m ^ 2 * sin t ^ 2)
def R := 2 * K k / √r
def time (t : ℝ) := ∫ u in (0 : ℝ)..t, speed u

theorem time_strictMono : StrictMono time := by
  intro x y hxy
  have h : 0 < ∫ t in x..y, speed t := intervalIntegral.integral_pos hxy
    continuous_speed.continuousOn (fun t _ => (speed_pos t).le)
    ⟨x, left_mem_Icc.mpr hxy.le, speed_pos x⟩
  have he : time x + (∫ t in x..y, speed t) = time y :=
    intervalIntegral.integral_add_adjacent_intervals
      (continuous_speed.intervalIntegrable _ _) (continuous_speed.intervalIntegrable _ _)
  exact (lt_add_of_pos_right _ h).trans_eq he

theorem time_zero : time 0 = 0 := by simp [time]

theorem time_pi : time π = R := by
  have he : (∫ x in (0 : ℝ)..π / 2, speed x) = ∫ x in π / 2..π, speed x := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2) speed π
    rw [show π - π / 2 = π / 2 by ring, sub_zero] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro x _
    simp [speed, radical]
  have hh : (∫ x in (0 : ℝ)..π / 2, speed x) = K k / √r := by
    unfold K
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [speed, radical, div_div, mul_comm]
  unfold time R
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_speed.intervalIntegrable 0 (π / 2)) (continuous_speed.intervalIntegrable _ π),
    ← he, hh]
  ring

theorem R_pos : 0 < R := by
  rw [← time_pi, ← time_zero]
  exact time_strictMono pi_pos

theorem circuit_admissible {a b : ℝ} (hab : a ≤ b) : Admissible circuit a b := by
  refine .arc hab (fun t _ => (chart_derivative t).1.differentiableAt) ?_
  rw [show density circuit = fun u => (speed u : ℂ) from funext pullback]
  exact (Complex.continuous_ofReal.comp continuous_speed).intervalIntegrable _ _

def loop : C(ℝ, Curve W) := ⟨fun t => point (π * t), continuous_point.comp (by fun_prop)⟩

theorem loop_closed : loop 0 = loop 1 := by
  change point (π * 0) = point (π * 1)
  simpa using (point_periodic 0).symm

theorem loop_derivative (t : ℝ) :
    HasDerivAt (localCoord (loop t) ∘ loop)
      (↑π * (denominator (loop t) * ↑(speed (π * t)))) t := by
  have hd : HasDerivAt (fun u => π * u) π t := by
    simpa using (hasDerivAt_id' t).const_mul π
  rw [← Complex.real_smul]
  exact (chart_derivative (π * t)).1.scomp t hd

theorem loop_density (t : ℝ) : density loop t = ↑(π * speed (π * t)) := by
  have h : denominator (loop t) ≠ 0 := (chart_derivative (π * t)).2
  rw [density, omega, (loop_derivative t).deriv, Complex.ofReal_mul]
  field_simp

theorem loop_admissible : Admissible loop 0 1 := by
  refine .arc zero_le_one (fun t _ => (loop_derivative t).differentiableAt) ?_
  rw [show density loop = fun t => (↑(π * speed (π * t)) : ℂ) from funext loop_density]
  have := continuous_speed
  exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem loop_integral : integral loop = (R : ℂ) := by
  rw [integral, show density loop = fun t => (↑(π * speed (π * t)) : ℂ) from funext loop_density,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left speed pi_pos.ne', mul_zero, mul_one, smul_eq_mul,
    mul_inv_cancel_left₀ pi_pos.ne', ← time_pi]
  rfl

/-! ### Real lift and exclusion of shorter complex cycles -/

theorem point_zero : point 0 = infinity W := at_pole sin_zero

theorem point_mid : (point (π / 2)).val = OnePoint.some ((r : ℂ), 0) := by
  rw [off_pole (by simp)]
  simp [affine, xCoord, yCoord, ordinate]

theorem no_return {t : ℝ} (ht : t ∈ Ioo 0 π) : point t ≠ infinity W := by
  rw [off_pole (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne']
  exact fun h => OnePoint.coe_ne_infty _ (congrArg Subtype.val h)

theorem continuous_time : Continuous time := by
  apply continuous_iff_continuousAt.mpr
  intro t
  exact (intervalIntegral.integral_hasDerivAt_right
    (continuous_speed.intervalIntegrable 0 t) (continuous_speed.stronglyMeasurableAtFilter _ _)
    continuous_speed.continuousAt).continuousAt

private theorem time_surj {x : ℝ} (hx : x ∈ Ico 0 R) :
    ∃ t ∈ Ico 0 π, time t = x := by
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc pi_pos.le continuous_time.continuousOn
    (show x ∈ Icc (time 0) (time π) by rw [time_zero, time_pi]; exact Ico_subset_Icc_self hx)
  exact ⟨t, ⟨ht.1, time_strictMono.lt_iff_lt.mp (by rw [he,time_pi]; exact hx.2)⟩, he⟩

section
variable {L : PeriodPair} (h : Normalized W L)

/-- Starting at zero determines the lift. Its imaginary part vanishes
because we have computed the actual density at every point. -/
theorem real_lift :
    ∃ u : C(ℝ, ℂ), u 0 = 0 ∧ project h ∘ u = circuit ∧ ∀ t : ℝ, u t = (time t : ℂ) := by
  obtain ⟨u, ⟨hu, he⟩, _⟩ := lift_existsUnique h circuit 0
    ((project_mem h (zero_mem _)).trans point_zero.symm)
  refine ⟨u,hu,he,fun t => ?_⟩
  have hd : density circuit = fun t => (speed t : ℂ) := funext pullback
  rcases le_total 0 t with ht | ht
  · have hi := integral_arc h he (circuit_admissible ht)
    rw [hu, sub_zero, hd, intervalIntegral.integral_ofReal] at hi
    exact hi.symm
  · have hi := integral_arc h he (circuit_admissible ht)
    rw [hu, zero_sub, intervalIntegral.integral_symm, hd, intervalIntegral.integral_ofReal] at hi
    exact (neg_inj.mp hi).symm

theorem project_time (t : ℝ) : project h (time t) = point t := by
  obtain ⟨u,_,he,hu⟩ := real_lift h
  rw [← hu]
  exact congrFun he t

include h in
theorem period_mem : (R : ℂ) ∈ L.lattice := by
  rw [← loop_integral]
  exact (closed_cycle h loop_closed loop_admissible).2

include h in
theorem least_lattice : IsLeast {x : ℝ | 0 < x ∧ (x : ℂ) ∈ L.lattice} R := by
  refine ⟨⟨R_pos, period_mem h⟩, ?_⟩
  rintro x ⟨hx,hm⟩
  by_contra! hlt
  obtain ⟨t,ht,he⟩ := time_surj ⟨hx.le,hlt⟩
  have ht' : 0 < t := time_strictMono.lt_iff_lt.mp (by rw [time_zero,he]; exact hx)
  apply no_return ⟨ht',ht.2⟩
  rw [← project_time h, he, project_mem h hm]

/-- The half-open arc contains the projection of every real parameter. -/
theorem project_real (x : ℝ) : project h x ∈ point '' Ico 0 π := by
  let n := ⌊x / R⌋
  have hb : x - n * R ∈ Ico 0 R := by
    have h₁ : (n : ℝ) * R ≤ x := (le_div_iff₀ R_pos).mp (Int.floor_le _)
    have h₂ : x < ((n : ℝ) + 1) * R := (div_lt_iff₀ R_pos).mp (Int.lt_floor_add_one _)
    constructor <;> linarith
  obtain ⟨t,ht,he⟩ := time_surj hb
  refine ⟨t,ht,?_⟩
  rw [← project_time h, project_eq_iff h, he]
  push_cast
  rw [sub_sub_cancel, ← zsmul_eq_mul]
  exact L.lattice.smul_mem n (period_mem h)

end

theorem primitive_complex :
    IsLeast {x : ℝ | 0 < x ∧ (x : ℂ) ∈ periods W} R := by
  obtain ⟨s,hs,he⟩ := exists_scale
  have h := normalized_scale hs he
  rw [periods_eq_lattice h]
  exact least_lattice h

theorem no_half_period : ((R / 2 : ℝ) : ℂ) ∉ periods W := by
  intro hm
  have := primitive_complex.2 (show R / 2 ∈ {x : ℝ | 0 < x ∧ (x : ℂ) ∈ periods W}
    from ⟨half_pos R_pos,hm⟩)
  linarith [R_pos]

/-- The scaled imaginary half-period has x = 0. It cannot be real since
the lifted real line has x ≥ r at every finite point. -/
private theorem scale_real {s : ℂ} (hs : s ≠ 0) (he : s ^ 2 = -3 * e / 4) :
    (s.re : ℂ) = s := by
  have hx : s.re ≠ 0 := by
    intro h₀
    have him : (s * half).im = 0 := by simp [half, tau, h₀]
    have h := normalized_scale hs he
    have hm := project_real h (s * half).re
    rw [show ((s * half).re : ℂ) = s * half from Complex.ext rfl (by simp [him])] at hm
    obtain ⟨t,_,ht'⟩ := hm
    have hoff : s * half ∉ (scale unitPair s hs).lattice :=
      mt (mul_mem_scale_lattice _ _ _ _).mp half_off
    rw [project_off h hoff] at ht'
    by_cases hsin : sin t = 0
    · rw [at_pole hsin] at ht'
      exact OnePoint.infty_ne_coe _ (congrArg Subtype.val ht')
    rw [off_pole hsin] at ht'
    have heq : (xCoord t : ℂ) = X W (scale unitPair s hs) (s * half) :=
      congrArg coordX ht'
    obtain ⟨a,b,_⟩ := coefficients
    have hz : X W (scale unitPair s hs) (s * half) = 0 := by
      rw [X, weierstrassP_scale, shift, a,b]
      change e / s ^ 2 - (-4 + 0 ^ 2 / 4) / 3 = 0
      rw [he]
      field_simp [half_invariants.1]
      norm_num
    exact div_ne_zero r_pos.ne' (pow_ne_zero 2 hsin)
      (Complex.ofReal_eq_zero.mp (heq.trans hz))
  have hsq : s.im * s.re = 0 := by
    have hi := congrArg Complex.im he
    have hi' : e.im = 0 := by simpa using congrArg Complex.im e_real.symm
    simp [pow_two, hi'] at hi
    linarith
  exact Complex.ext rfl (by simp [(mul_eq_zero.mp hsq).resolve_right hx])

/-- The unrotated rectangle, at an intrinsically determined positive scale. -/
theorem normalized : Normalized W (pair R_pos) := by
  obtain ⟨s,hs,he⟩ := exists_scale
  have hre := scale_real hs he
  let a := |s.re|
  have ha : 0 < a := abs_pos.mpr (fun hz => hs (by rw [← hre,hz,Complex.ofReal_zero]))
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hsq : (a : ℂ) ^ 2 = -3 * e / 4 := by
    rw [← Complex.ofReal_pow, show a ^ 2 = s.re ^ 2 from sq_abs _, Complex.ofReal_pow, hre, he]
  have hpair : scale unitPair a hac = pair ha := by
    simp [scale, unitPair, pair, mul_comm]
  have hn := normalized_scale hac hsq
  rw [hpair] at hn
  have hi := (Rectangle.primitive_real_period ha).2.2.2
  rw [periods_eq_lattice (model_normalized _)] at hi
  have heq : a = R := hi.unique (least_lattice hn)
  exact (show ∀ b : ℝ, a = b → ∀ hb : 0 < b, Normalized W (pair hb) from
    fun b h hb => by subst b; exact hn) R heq R_pos

theorem all_periods :
    periods W = ((pair R_pos).lattice : Set ℂ) := periods_eq_lattice normalized

theorem real_periods (x : ℝ) :
    (x : ℂ) ∈ periods W ↔ ∃ m : ℤ, x = (m : ℝ) * R := by
  rw [all_periods, ← periods_eq_lattice (model_normalized (pair R_pos))]
  exact Rectangle.real_periods R_pos x

theorem cm_action :
    EllipticCMAction.PreservesLattice (pair R_pos) tau := cm R_pos

theorem multiplier_ring (α : ℂ) :
    EllipticCMAction.PreservesLattice (pair R_pos) α ↔
      ∃ m n : ℤ, α = (m : ℂ) + (n : ℂ) * tau := by
  constructor
  · intro h
    obtain ⟨m,n,he⟩ := PeriodPair.mem_lattice.mp (h _ (pair R_pos).ω₁_mem_lattice)
    refine ⟨m,n,mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr R_pos.ne') ?_⟩
    simp only [pair] at he
    linear_combination -he
  · rintro ⟨m,n,rfl⟩ z hz
    rw [add_mul, mul_assoc, ← zsmul_eq_mul, ← zsmul_eq_mul]
    exact (pair R_pos).lattice.add_mem ((pair R_pos).lattice.smul_mem m hz)
      ((pair R_pos).lattice.smul_mem n (cm_action z hz))

/-! ### Identifying the connected component in the real locus -/

def realLocus : Set (Curve W) :=
  {p | p.val.map (fun q => (conj q.1, conj q.2)) = p.val}

def identityComponent := connectedComponentIn realLocus (infinity W)

theorem point_real (t : ℝ) : point t ∈ realLocus := by
  by_cases h : sin t = 0
  · rw [at_pole h]; exact rfl
  rw [off_pole h]
  simp [realLocus, affine]

theorem conjugate_projection (z : ℂ) :
    (project normalized (conj z)).val =
      (project normalized z).val.map (fun q => (conj q.1, conj q.2)) := by
  let L := pair R_pos
  have hx : L.weierstrassP (conj z) = conj (L.weierstrassP z) := by
    unfold L
    rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, Complex.conj_tsum]
    conv_lhs => rw [← (conjugation R_pos).tsum_eq]
    apply tsum_congr
    intro w
    simp [conjugation]
  have hy : L.derivWeierstrassP (conj z) = conj (L.derivWeierstrassP z) := by
    unfold L
    rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP, map_neg, Complex.conj_tsum]
    congr 1
    conv_lhs => rw [← (conjugation R_pos).tsum_eq]
    apply tsum_congr
    intro w
    simp [conjugation, map_ofNat]
  by_cases h : z ∈ L.lattice
  · rw [project_mem normalized h, project_mem normalized (stable R_pos _ h)]
    rfl
  have h' : conj z ∉ L.lattice := fun hz => h (by simpa using stable R_pos _ hz)
  rw [project_off normalized h, project_off normalized h']
  unfold L at hx hy
  simp [affine, X, Y, shift, hx, hy, map_ofNat]

private theorem point_image : point '' Ico 0 π = range point := by
  refine Subset.antisymm (image_subset_range _ _) ?_
  rintro _ ⟨t,rfl⟩
  rw [← project_time normalized t]
  exact project_real normalized _

private theorem closed_range : IsClosed (range point) := by
  have he : range point = point '' Icc 0 π := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rw [← point_image]
    exact image_mono Ico_subset_Icc_self
  rw [he]
  exact (isCompact_Icc.image continuous_point).isClosed

/-- A conjugation-invariant neighborhood in one sheet forces any lift of
a real point in that neighborhood to be real. -/
private theorem open_in_real (p : Curve W) (hp : p ∈ range point) :
    range point ∪ realLocusᶜ ∈ 𝓝 p := by
  obtain ⟨t,rfl⟩ := hp
  rw [← project_time normalized t]
  have hloc := (covering normalized).isLocalHomeomorph
  obtain ⟨f,hf,he⟩ := hloc (time t)
  let U := f.source ∩ (conj ⁻¹' f.source)
  have hu : U ∈ 𝓝 (↑(time t) : ℂ) := (f.open_source.inter
    (f.open_source.preimage Complex.continuous_conj)).mem_nhds ⟨hf, by simpa using hf⟩
  apply mem_of_superset (hloc.isOpenMap.image_mem_nhds hu)
  rintro p ⟨z,⟨hz,hz'⟩,rfl⟩
  by_cases hp : project normalized z ∈ realLocus
  · have hconj : project normalized (conj z) = project normalized z :=
      Subtype.ext ((conjugate_projection z).trans hp)
    rw [he] at hconj
    have hr : conj z = z := f.injOn hz' hz hconj
    obtain ⟨x,rfl⟩ := Complex.conj_eq_iff_real.mp hr
    exact Or.inl (point_image ▸ project_real normalized x)
  · exact Or.inr hp

theorem range_eq_component : range point = identityComponent := by
  have ho : infinity W ∈ range point := ⟨0,point_zero⟩
  have hreal : range point ⊆ realLocus := by rintro _ ⟨t,rfl⟩; exact point_real t
  refine Subset.antisymm ((isPreconnected_range continuous_point).subset_connectedComponentIn
    ho hreal) ?_
  let U := interior (range point ∪ realLocusᶜ)
  have hsub : identityComponent ⊆ realLocus := connectedComponentIn_subset _ _
  have hu : range point ⊆ U := fun p hp => mem_interior_iff_mem_nhds.mpr (open_in_real p hp)
  have hv : identityComponent ⊆ U ∪ (range point)ᶜ := by
    intro p _
    by_cases h : p ∈ range point
    · exact Or.inl (hu h)
    · exact Or.inr h
  have hdisj : identityComponent ∩ (U ∩ (range point)ᶜ) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨hp,hp',hn⟩
    exact (interior_subset hp').elim hn (fun h => h (hsub hp))
  have hc : IsPreconnected identityComponent := isPreconnected_connectedComponentIn
  rcases isPreconnected_iff_subset_of_disjoint.mp hc U _ isOpen_interior
      closed_range.isOpen_compl hv hdisj with h|h
  · exact fun p hp => (interior_subset (h hp)).resolve_right (not_not.mpr (hsub hp))
  · exact False.elim (h (mem_connectedComponentIn (hreal ho)) ho)

private theorem no_repeat {s t : ℝ} (hs : s ∈ Ico 0 π) (ht : t ∈ Ico 0 π)
    (hlt : s < t) (he : point s = point t) : False := by
  rw [← project_time normalized s, ← project_time normalized t, project_eq_iff normalized,
    ← Complex.ofReal_sub] at he
  have hmin := (least_lattice normalized).2
    (show time t - time s ∈ {x : ℝ | 0 < x ∧ (x : ℂ) ∈ (pair R_pos).lattice}
      from ⟨sub_pos.mpr (time_strictMono hlt), he⟩)
  linarith [time_strictMono.monotone hs.1, time_strictMono ht.2, time_zero, time_pi]

/-- The fundamental half-open interval represents ℝ / πℤ exactly once. -/
theorem once_around : BijOn point (Ico 0 π) identityComponent := by
  rw [← range_eq_component, ← point_image]
  refine ⟨mapsTo_image _ _, ?_, fun _ h => h⟩
  intro s hs t ht he
  exact le_antisymm (le_of_not_gt fun h => no_repeat ht hs h he.symm)
    (le_of_not_gt fun h => no_repeat hs ht h he)

def componentPeriods : Set ℂ :=
  {d | ∃ γ : C(ℝ, Curve W), (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ identityComponent) ∧
    γ 0 = γ 1 ∧ Admissible γ 0 1 ∧ integral γ = d}

theorem loop_component (t : ℝ) : loop t ∈ identityComponent := by
  rw [← range_eq_component]
  exact ⟨π * t,rfl⟩

theorem primitive_component :
    IsLeast {x : ℝ | 0 < x ∧ (x : ℂ) ∈ componentPeriods} R := by
  refine ⟨⟨R_pos, loop, fun t _ => loop_component t, loop_closed, loop_admissible, loop_integral⟩, ?_⟩
  rintro x ⟨hx,γ,_,hc,ha,hi⟩
  exact primitive_complex.2 (show x ∈ {v : ℝ | 0 < v ∧ (v : ℂ) ∈ periods W} from
    ⟨hx,γ,hc,ha,hi⟩)

private theorem representative (x : AddCircle π) : ∃ t ∈ Ico 0 π, (t : AddCircle π) = x := by
  let hπ : Fact (0 < π) := ⟨pi_pos⟩
  have he := AddCircle.coe_image_Ico_eq π 0
  rw [zero_add] at he
  exact (show x ∈ ((↑) : ℝ → AddCircle π) '' Ico 0 π by rw [he]; exact mem_univ x)

/-- The quotient map is a homeomorphism for the actual subspace topology. -/
def circle : AddCircle π ≃ₜ identityComponent := by
  letI : Fact (0 < π) := ⟨pi_pos⟩
  let f : AddCircle π → identityComponent := fun x => ⟨point_periodic.lift x, by
    obtain ⟨t,ht,rfl⟩ := representative x
    rw [point_periodic.lift_coe]
    exact once_around.mapsTo ht⟩
  have hf : Continuous f := by
    apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples π)).continuous_iff.mpr
    exact continuous_point.subtype_mk _
  have hb : Function.Bijective f := by
    constructor
    · intro x y hxy
      obtain ⟨s,hs,rfl⟩ := representative x
      obtain ⟨t,ht,rfl⟩ := representative y
      exact congrArg _ (once_around.injOn hs ht (congrArg Subtype.val hxy))
    · rintro ⟨p,hp⟩
      obtain ⟨t,_,rfl⟩ := once_around.surjOn hp
      exact ⟨↑t,Subtype.ext (point_periodic.lift_coe t)⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf

theorem circle_apply (t : ℝ) : (circle ↑t).val = point t := point_periodic.lift_coe t

theorem chart_of_triple {t : ℝ} (h : sin t ≠ 0) :
    (point t).val = OnePoint.some
      ((↑((triple t).1 / (triple t).2.2) : ℂ), (↑((triple t).2.1 / (triple t).2.2) : ℂ)) := by
  rw [off_pole h]
  have he : (triple t).1 / (triple t).2.2 = xCoord t := by
    dsimp only [triple, xCoord]
    field_simp
  rw [he]
  rfl

theorem branches {t : ℝ} (ht : t ∈ Ioo 0 (π / 2)) :
    xCoord (π - t) = xCoord t ∧ yCoord (π - t) = -yCoord t ∧ yCoord t < 0 := by
  have hs := sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2,pi_pos])
  have hc := cos_pos_of_mem_Ioo (show t ∈ Ioo (-(π / 2)) (π / 2) from
    ⟨by linarith [ht.1,pi_pos],ht.2⟩)
  refine ⟨by simp [xCoord], by simp [yCoord, ordinate, radical, neg_div], ?_⟩
  unfold yCoord ordinate
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos r_pos (sqrt_pos.mpr r_pos))) hc)
      (radical_pos t)) (pow_pos hs 3)

/-! ### Exact inputs for the rational-curve interface -/

theorem short_coefficients :
    (E.toShortNF • E).a₄ = -10 / 3 ∧ (E.toShortNF • E).a₆ = -56 / 27 := by
  norm_num [WeierstrassCurve.toShortNF, mul_smul, WeierstrassCurve.toCharNeTwoNF, E,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, invOf_eq_inv]

theorem paper_invariants :
    (pair R_pos).g₂ = -4 * ((E.toShortNF • E).a₄ : ℂ) ∧
    (pair R_pos).g₃ = -4 * ((E.toShortNF • E).a₆ : ℂ) := by
  obtain ⟨h₂,h₃⟩ := (normalized_iff _).mp normalized
  rw [h₂,h₃,short_coefficients.1,short_coefficients.2]
  norm_num

theorem orientation : 0 < ((pair R_pos).ω₂ / (pair R_pos).ω₁).im := by
  change 0 < (tau * (R : ℂ) / R).im
  rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr R_pos.ne')]
  exact tau_im

theorem noninteger (n : ℤ) : tau ≠ (n : ℂ) := by
  intro h
  have := tau_im
  simp [h] at this

/-- The normalized covering, the real parameter upstairs and the
entire period set on the original rational equation. -/
theorem bridge :
    IsCoveringMap (project normalized) ∧
    (∀ t : ℝ, project normalized (time t) = point t) ∧
    (∀ z v : ℂ, omega (project normalized z)
      (deriv (localCoord (project normalized z) ∘ project normalized) z * v) = v) ∧
    periods W = ((pair R_pos).lattice : Set ℂ) :=
  ⟨covering normalized, project_time normalized, pullback_omega normalized, all_periods⟩

theorem pilot :
    E.IsElliptic ∧ Normalized (E.map (algebraMap ℚ ℂ)) (pair R_pos) ∧
    BijOn point (Ico 0 π) identityComponent ∧
    loop 0 = loop 1 ∧ Admissible loop 0 1 ∧ integral loop = ↑(2 * K k / √r) ∧
    IsLeast {x : ℝ | 0 < x ∧ (x : ℂ) ∈ componentPeriods} R ∧
    IsLeast {x : ℝ | 0 < x ∧ (x : ℂ) ∈ periods W} R :=
  ⟨elliptic, normalized, once_around, loop_closed, loop_admissible, loop_integral,
    primitive_component, primitive_complex⟩

end CmPeriodsRidout.CurveBridge.SqrtTwo
