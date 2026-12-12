import CmPeriodsRidout.BareCurveRidout

/-!
# A rational two-isogeny on y² = x³ − 4x² + 2x

The map is defined over ℚ(√−2). Its analytic germs come from inversion of
one-variable functions on the equation. The group calculation uses ordinary
secants and the group law to move away from the finitely many exceptions.
-/

noncomputable section
namespace CmPeriodsRidout.CurveBridge.SqrtTwo

open Filter Set Topology WeierstrassCurve.Affine
open Classical
open scoped OnePoint
attribute [local instance] elliptic

private def c : ℂ := Complex.I / (2 * (Real.sqrt 2 : ℂ))

private theorem c_sq : c ^ 2 = -1 / 8 := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [c, div_pow, mul_pow, Complex.I_sq, hs]
  norm_num

private theorem c_ne : c ≠ 0 := by
  intro h
  have := c_sq
  norm_num [h] at this

def isoX (x : ℂ) := -(x ^ 2 - 4 * x + 2) / (2 * x)
def isoY (x y : ℂ) := (Complex.I / (2 * (Real.sqrt 2 : ℂ))) * ((x ^ 2 - 2) * y / x ^ 2)

theorem rationalIsogeny_eq_on_curve {x y : ℂ} (h : W.toAffine.Equation x y) (hx : x ≠ 0) :
    W.toAffine.Equation (isoX x) (isoY x y) := by
  rw [equation]
  change (c * ((x ^ 2 - 2) * y / x ^ 2)) ^ 2 = _
  rw [mul_pow, c_sq, div_pow, mul_pow, (equation x y).mp h]
  unfold isoX
  field_simp
  ring

/-- The two exceptional points are the origin of the affine plane and infinity. -/
def rationalIsogeny : Curve W → Curve W
  | ⟨∞, _⟩ => infinity W
  | ⟨OnePoint.some (x, y), h⟩ =>
    if hx : x = 0 then infinity W
    else affine W (isoX x) (isoY x y) (rationalIsogeny_eq_on_curve h hx)

theorem rationalIsogeny_infinity : rationalIsogeny (infinity W) = infinity W := rfl

theorem rationalIsogeny_kernel {y : ℂ} (h : W.toAffine.Equation 0 y) :
    rationalIsogeny (affine W 0 y h) = infinity W := by
  simp [affine, rationalIsogeny]

theorem rationalIsogeny_affine {x y : ℂ} (h : W.toAffine.Equation x y) (hx : x ≠ 0) :
    rationalIsogeny (affine W x y h) =
      affine W _ _ (rationalIsogeny_eq_on_curve h hx) := by
  simp [affine, rationalIsogeny, hx]

private theorem zero_ordinate {y : ℂ} (h : W.toAffine.Equation 0 y) : y = 0 := by
  simpa using (equation 0 y).mp h

/-- The entire kernel consists of infinity and the affine point (0,0). -/
theorem rationalIsogeny_eq_infinity_iff (p : Curve W) :
    rationalIsogeny p = infinity W ↔
      p = infinity W ∨ p = affine W 0 0 ((equation 0 0).mpr (by norm_num)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, h⟩ := p
    induction p using OnePoint.rec with
    | infty => exact fun _ => Or.inl rfl
    | coe q =>
      obtain ⟨x, y⟩ := q
      change W.toAffine.Equation x y at h
      intro e
      by_cases hx : x = 0
      · subst x
        obtain rfl := zero_ordinate h
        exact Or.inr rfl
      change rationalIsogeny (affine W x y h) = infinity W at e
      rw [rationalIsogeny_affine h hx] at e
      exact (OnePoint.coe_ne_infty _ (congrArg Subtype.val e)).elim
  · rintro (rfl | rfl)
    · exact rationalIsogeny_infinity
    · exact rationalIsogeny_kernel _

private theorem neg_y (x y : ℂ) : W.toAffine.negY x y = -y := by
  rw [negY, coefficients.1, coefficients.2.2.1]
  ring

private abbrev Pt := W.toAffine.Point

private def onPoints (P : Pt) :=
  geometricEquiv W (rationalIsogeny ((geometricEquiv W).symm P))

private theorem on_some {x y : ℂ} (h : W.toAffine.Nonsingular x y) (hx : x ≠ 0) :
    onPoints (.some x y h) = .mk (rationalIsogeny_eq_on_curve h.1 hx) := by
  change geometricEquiv W (rationalIsogeny (affine W x y h.1)) = _
  rw [rationalIsogeny_affine _ hx]
  rfl

private theorem on_kernel {y : ℂ} (h : W.toAffine.Nonsingular 0 y) :
    onPoints (.some 0 y h) = 0 := by
  change geometricEquiv W (rationalIsogeny (affine W 0 y h.1)) = _
  rw [rationalIsogeny_kernel]
  rfl

/-! ### Algebra of secants -/

/-- The sum on the line y = m x + b is the reflection of its third intersection. -/
private theorem chord {x y u v m b s : ℂ} (h : W.toAffine.Nonsingular x y)
    (k' : W.toAffine.Nonsingular u v) (hne : x ≠ u)
    (hy : y = m * x + b) (hv : v = m * u + b) (hs : s = m ^ 2 + 4 - x - u) :
    ∃ H : W.toAffine.Nonsingular s (-(m * s + b)),
      Point.some _ _ h + Point.some _ _ k' = Point.some _ _ H := by
  have hm : W.toAffine.slope x u y v = m := by
    rw [slope_of_X_ne hne, div_eq_iff (sub_ne_zero.mpr hne), hy, hv]
    ring
  have hx : W.toAffine.addX x u (W.toAffine.slope x u y v) = s := by
    rw [hm, addX, coefficients.1, coefficients.2.1, hs]
    ring
  have ht : W.toAffine.addY x u y (W.toAffine.slope x u y v) = -(m * s + b) := by
    rw [addY, neg_y, negAddY, hx, hm, hy]
    ring
  rw [Point.add_of_X_ne hne]
  have H := nonsingular_add h k' (fun e => hne e.1)
  rw [ht, hx] at H
  refine ⟨H, ?_⟩
  rw [Point.some.injEq]
  exact ⟨hx, ht⟩

/-- Vieta's identities, including the cases where the third root is repeated. -/
private theorem vieta {x y u v m b s : ℂ} (h : W.toAffine.Equation x y)
    (k' : W.toAffine.Equation u v) (hne : x ≠ u)
    (hy : y = m * x + b) (hv : v = m * u + b) (hs : s = m ^ 2 + 4 - x - u) :
    x * u + u * s + x * s = 2 - 2 * m * b ∧ x * u * s = b ^ 2 := by
  rw [equation, hy] at h
  rw [equation, hv] at k'
  subst s
  constructor
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination h - k'
  · apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination u * h - x * k'

private def imageSlope (m b : ℂ) := -2 * c * (m - 2 / b)
private def imageOffset (m b : ℂ) := c * (4 * m + b + 2 * m ^ 2 / b)

/-- All three intersections with y = mx + b map to the same line when b ≠ 0. -/
private theorem image_line {x y m b : ℂ} (h : W.toAffine.Equation x y)
    (hx : x ≠ 0) (hb : b ≠ 0) (hy : y = m * x + b) :
    isoY x y = imageSlope m b * isoX x + imageOffset m b := by
  rw [equation, hy] at h
  rw [hy]
  change c * ((x ^ 2 - 2) * (m * x + b) / x ^ 2) = _
  unfold imageSlope imageOffset isoX
  field_simp
  linear_combination -2 * c * h

/-- Summing the reciprocal roots identifies the third image abscissa
even if the line has a repeated intersection. -/
private theorem image_sum {x u s m b : ℂ} (hx : x ≠ 0) (hu : u ≠ 0)
    (hs : s ≠ 0) (hb : b ≠ 0) (he : s = m ^ 2 + 4 - x - u)
    (hp : x * u + u * s + x * s = 2 - 2 * m * b) (hq : x * u * s = b ^ 2) :
    isoX s = imageSlope m b ^ 2 + 4 - isoX x - isoX u := by
  have hi : 1 / x + 1 / u + 1 / s = (2 - 2 * m * b) / b ^ 2 := by
    rw [← hp, ← hq]
    field_simp
    ring
  have H (z : ℂ) (hz : z ≠ 0) : isoX z = 2 - z / 2 - 1 / z := by
    unfold isoX
    field_simp
    ring
  rw [H x hx, H u hu, H s hs, imageSlope, mul_pow, mul_pow, c_sq]
  rw [show (2 - 2 * m * b) / b ^ 2 = 2 / b ^ 2 - 2 * m / b by field_simp] at hi
  linear_combination -hi - he / 2

private theorem image_distinct {x u : ℂ} (hx : x ≠ 0) (hu : u ≠ 0)
    (hne : x ≠ u) (hd : u ≠ 2 / x) : isoX x ≠ isoX u := by
  intro he
  unfold isoX at he
  field_simp at he
  apply hd
  rw [eq_div_iff hx]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination -he

/-- Adding (0,0) changes (u,v) to (2/u,−2v/u²), fixing its image. -/
private theorem through_kernel {u v : ℂ} (h : W.toAffine.Nonsingular 0 0)
    (k' : W.toAffine.Nonsingular u v) (hu : u ≠ 0) :
    onPoints (Point.some _ _ h + Point.some _ _ k') =
      onPoints (Point.some _ _ h) + onPoints (Point.some _ _ k') := by
  have hs : 2 / u = (v / u) ^ 2 + 4 - 0 - u := by
    rw [div_pow, (equation u v).mp k'.1]
    field_simp
    ring
  obtain ⟨H, e⟩ := chord h k' (Ne.symm hu) (by ring : (0 : ℂ) = v / u * 0 + 0)
    (by rw [div_mul_cancel₀ _ hu, add_zero]) hs
  rw [e, on_kernel, zero_add, on_some _ hu, on_some _ (div_ne_zero two_ne_zero hu)]
  simp only [Point.mk, Point.some.injEq]
  constructor
  · unfold isoX
    field_simp
    ring
  · unfold isoY
    congr 1
    field_simp
    ring

private def abscissa : Pt → ℂ
  | .zero => 0
  | .some x _ _ => x

private theorem ordinary_chord {x y u v : ℂ} (h : W.toAffine.Nonsingular x y)
    (k' : W.toAffine.Nonsingular u v) (hx : x ≠ 0) (hu : u ≠ 0)
    (hne : x ≠ u) (hd : u ≠ 2 / x)
    (ht : abscissa (Point.some _ _ h + Point.some _ _ k') ≠ 0) :
    onPoints (Point.some _ _ h + Point.some _ _ k') =
      onPoints (Point.some _ _ h) + onPoints (Point.some _ _ k') := by
  let m := (y - v) / (x - u)
  let b := y - m * x
  let s := m ^ 2 + 4 - x - u
  have hy : y = m * x + b := by unfold b; ring
  have hv : v = m * u + b := by
    unfold b m
    linear_combination div_mul_cancel₀ (y - v) (sub_ne_zero.mpr hne)
  obtain ⟨H, e⟩ := chord h k' hne hy hv (rfl : s = _)
  rw [e] at ht
  have hs : s ≠ 0 := ht
  obtain ⟨hp, hq⟩ := vieta h.1 k'.1 hne hy hv (rfl : s = _)
  have hb : b ≠ 0 := fun hz => mul_ne_zero (mul_ne_zero hx hu) hs
    (hq.trans (by rw [hz, zero_pow (by decide : 2 ≠ 0)]))
  have hline := image_line H.1 hs (neg_ne_zero.mpr hb) (by ring : -(m * s + b) = (-m) * s + -b)
  have ht' : isoY s (-(m * s + b)) = -(imageSlope m b * isoX s + imageOffset m b) := by
    rw [hline]
    unfold imageSlope imageOffset
    simp only [div_neg_eq_neg_div]
    ring
  obtain ⟨_, he⟩ := chord (equation_iff_nonsingular.mp (rationalIsogeny_eq_on_curve h.1 hx))
    (equation_iff_nonsingular.mp (rationalIsogeny_eq_on_curve k'.1 hu))
    (image_distinct hx hu hne hd) (image_line h.1 hx hb hy) (image_line k'.1 hu hb hv)
    (image_sum hx hu hs hb rfl hp hq)
  rw [e, on_some _ hs, on_some _ hx, on_some _ hu]
  simp only [Point.mk, he, ht']

private theorem point_over (x : ℂ) : ∃ p : Pt, abscissa p = x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - 4 * x ^ 2 + 2 * x)
    (by decide : 0 < 2)
  exact ⟨.mk ((equation x y).mpr hy), rfl⟩

private theorem avoid (x : ℂ) : ∀ᶠ p in (cofinite : Filter Pt), abscissa p ≠ x := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 3 - 4 * x ^ 2 + 2 * x)
    (by decide : 0 < 2)
  have h := equation_iff_nonsingular.mp ((equation x y).mpr hy)
  filter_upwards [eventually_cofinite_ne (0 : Pt), eventually_cofinite_ne (Point.some x y h),
    eventually_cofinite_ne (-Point.some x y h)] with p h0 h1 h2
  cases p with
  | zero => exact (h0 rfl).elim
  | some u v k' => exact fun e =>
      (Point.X_eq_iff (h₁ := k') (h₂ := h)).mp e |>.elim h1 h2

private theorem generic_add (p : Pt) :
    ∀ᶠ q in (cofinite : Filter Pt), onPoints (p + q) = onPoints p + onPoints q := by
  have shift := (add_right_injective p).tendsto_cofinite
  filter_upwards [avoid 0, avoid (abscissa p), avoid (2 / abscissa p),
    shift.eventually (avoid 0)] with q hu hne hd ht
  cases q with
  | zero => exact (hu rfl).elim
  | some u v k' =>
    cases p with
    | zero => exact (zero_add (onPoints (.some u v k'))).symm
    | some x y h =>
      by_cases hx : x = 0
      · subst x
        obtain rfl := zero_ordinate h.1
        exact through_kernel h k' hu
      exact ordinary_chord h k' hx hu (Ne.symm hne) hd ht

/-- Translate all three sums by a common auxiliary point. Only finitely many
choices are excluded, so this covers tangents and inverse pairs as well. -/
private theorem onPoints_add (p q : Pt) : onPoints (p + q) = onPoints p + onPoints q := by
  let : Infinite Pt := Infinite.of_surjective abscissa point_over
  obtain ⟨t, h, k', e⟩ := ((generic_add (p + q)).and ((generic_add q).and
    ((add_right_injective q).tendsto_cofinite.eventually (generic_add p)))).exists
  apply add_right_cancel (b := onPoints t)
  rw [← h, add_assoc, e, k', add_assoc]

theorem rationalIsogeny_add (p q : Curve W) :
    rationalIsogeny (geometricAdd p q) = geometricAdd (rationalIsogeny p) (rationalIsogeny q) := by
  apply (geometricEquiv W).injective
  simpa only [geometricAdd, onPoints, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
    onPoints_add (geometricEquiv W p) (geometricEquiv W q)

/-! ### Coordinates on the cubic -/

private def Germ (p : Curve W) (F : Curve W → ℂ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticAt ℂ f (localCoord p p) ∧
    ∀ᶠ q in 𝓝 p, F q = f (localCoord p q)

private theorem Germ.inverse {p : Curve W} {F : Curve W → ℂ} {g : ℂ → ℂ}
    (hc : ContinuousAt F p) (ha : AnalyticAt ℂ g (F p)) (hd : deriv g (F p) ≠ 0)
    (he : ∀ᶠ q in 𝓝 p, g (F q) = localCoord p q ^ 2) : Germ p F := by
  let i := ha.hasStrictDerivAt.localInverse g _ _ hd
  have hi : AnalyticAt ℂ i (localCoord p p ^ 2) := by
    rw [← he.self_of_nhds]
    exact ha.analyticAt_localInverse hd
  refine ⟨fun z => i (z ^ 2), hi.comp (f := fun z => z ^ 2) (by fun_prop), ?_⟩
  filter_upwards [he, hc.tendsto.eventually (ha.hasStrictDerivAt.eventually_left_inverse hd)]
    with q hq hiq
  rw [← hq]
  exact hiq.symm

private theorem affine_eventually {x y : ℂ} (h : W.toAffine.Equation x y) :
    ∀ᶠ q in 𝓝 (affine W x y h), ∃ u v H, q = affine W u v H := by
  have hv := (continuous_subtype_val (p := fun p : OnePoint (ℂ × ℂ) =>
    p.elim True fun q => W.toAffine.Equation q.1 q.2)).continuousAt (x := affine W x y h)
  filter_upwards [hv.preimage_mem_nhds (OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds
    ⟨(x, y), rfl⟩)] with q hq
  obtain ⟨⟨u, v⟩, he⟩ := hq
  obtain ⟨q, hq⟩ := q
  change OnePoint.some (u, v) = q at he
  subst q
  exact ⟨u, v, hq, rfl⟩

private theorem affine_cont {x y : ℂ} (h : W.toAffine.Equation x y) :
    ContinuousAt coordX (affine W x y h) ∧ ContinuousAt coordY (affine W x y h) := by
  have H (f : ℂ × ℂ → ℂ) (hf : Continuous f) :
      ContinuousAt (fun q : Curve W => q.val.elim 0 f) (affine W x y h) := by
    have h' : ContinuousAt (fun p : OnePoint (ℂ × ℂ) => p.elim 0 f) (↑(x, y)) := by
      rw [OnePoint.continuousAt_coe]
      exact hf.continuousAt
    exact h'.comp (f := fun q : Curve W => q.val)
      (continuous_subtype_val.continuousAt (x := affine W x y h))
  exact ⟨H _ continuous_fst, H _ continuous_snd⟩

private theorem cubic_eq (q : Curve W) :
    coordY q ^ 2 = coordX q ^ 3 - 4 * coordX q ^ 2 + 2 * coordX q := by
  obtain ⟨q, h⟩ := q
  induction q using OnePoint.rec with
  | infty => change (0 : ℂ) ^ 2 = 0 ^ 3 - 4 * 0 ^ 2 + 2 * 0; norm_num
  | coe q => exact (equation q.1 q.2).mp h

/-- Where y vanishes, invert the cubic at its simple root and use y as
the local parameter. Elsewhere, locally invert squaring and use x. -/
private theorem affine_germs {x y : ℂ} (h : W.toAffine.Equation x y) :
    Germ (affine W x y h) coordX ∧ Germ (affine W x y h) coordY := by
  have hl : localCoord (affine W x y h) = if y = 0 then coordY else coordX := by
    classical
    simp only [localCoord, affine, OnePoint.elim_some, Fy, coefficients.1, coefficients.2.2.1]
    simp
  obtain ⟨hx, hy⟩ := affine_cont h
  split_ifs at hl with h0
  · subst y
    refine ⟨Germ.inverse (g := fun z => z ^ 3 - 4 * z ^ 2 + 2 * z) hx
      (by fun_prop) ?_ (Eventually.of_forall fun q => by rw [hl, cubic_eq]),
      id, analyticAt_id, Eventually.of_forall fun q => by rw [hl]; rfl⟩
    have hn := ((nonsingular_iff _ _).mp (equation_iff_nonsingular.mp h)).2
    rw [coefficients.1, coefficients.2.1, coefficients.2.2.1, coefficients.2.2.2.1] at hn
    simp at hn
    change deriv (fun z : ℂ => z ^ 3 - 4 * z ^ 2 + 2 * z) x ≠ 0
    have hd := (((hasDerivAt_id' x).pow 3).sub (((hasDerivAt_id' x).pow 2).const_mul 4)).add
      ((hasDerivAt_id' x).const_mul 2)
    erw [hd.deriv]
    norm_num
    intro e
    apply hn
    linear_combination -e
  · refine ⟨⟨id, analyticAt_id, Eventually.of_forall fun q => by rw [hl]; rfl⟩, ?_⟩
    let g := fun z : ℂ => z ^ 2
    have hg : AnalyticAt ℂ g y := by unfold g; fun_prop
    have hn : deriv g y ≠ 0 := by
      simpa [g] using (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) h0)
    let i := hg.hasStrictDerivAt.localInverse g _ _ hn
    have hi : AnalyticAt ℂ i (x ^ 3 - 4 * x ^ 2 + 2 * x) := by
      rw [← (equation x y).mp h]
      exact hg.analyticAt_localInverse hn
    refine ⟨fun z => i (z ^ 3 - 4 * z ^ 2 + 2 * z), ?_, ?_⟩
    · rw [hl]
      exact hi.comp (f := fun z => z ^ 3 - 4 * z ^ 2 + 2 * z) (by fun_prop)
    · filter_upwards [hy.tendsto.eventually (hg.hasStrictDerivAt.eventually_left_inverse hn)]
        with q hq
      rw [hl, ← cubic_eq]
      exact hq.symm

/-- The x-coordinate escapes every compact set at infinity, since y² is
bounded whenever x is bounded. -/
private theorem escapes : Tendsto (fun q : Curve W => ‖coordX q‖)
    (𝓝[≠] (infinity W)) atTop := by
  apply tendsto_atTop.2
  intro b
  let f := fun z : ℂ => ‖z ^ 3 - 4 * z ^ 2 + 2 * z‖
  obtain ⟨d, hd⟩ := ((isCompact_closedBall (0 : ℂ) b).image
    (show Continuous f by unfold f; fun_prop)).bddAbove
  let K := Metric.closedBall (0 : ℂ) b ×ˢ Metric.closedBall (0 : ℂ) (|d| + 1)
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have H : Tendsto (fun q : Curve W => q.val) (𝓝[≠] (infinity W)) (𝓝 ∞) :=
    continuous_subtype_val.continuousAt.continuousWithinAt
  filter_upwards [OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mp H K ⟨hk.isClosed, hk⟩,
    self_mem_nhdsWithin] with q hq hn
  rcases hq with ⟨⟨x, y⟩, hxy, e⟩ | e
  · obtain ⟨q, hq⟩ := q
    change OnePoint.some (x, y) = q at e
    subst q
    change b ≤ ‖x‖
    by_contra! hx
    have hx' : x ∈ Metric.closedBall (0 : ℂ) b := by simpa using hx.le
    have hy : ‖y‖ ^ 2 ≤ d := by
      rw [← norm_pow, (equation x y).mp hq]
      exact hd (mem_image_of_mem f hx')
    apply hxy
    refine ⟨hx', ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    nlinarith [le_abs_self d, sq_nonneg (‖y‖ - 1)]
  · exact (hn (Subtype.ext e)).elim

private def reciprocal (p : Curve W) := (coordX p)⁻¹

private theorem reciprocal_cont : ContinuousAt reciprocal (infinity W) := by
  rw [continuousAt_iff_punctured_nhds, show reciprocal (infinity W) = 0 from inv_zero]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [reciprocal, norm_inv, Function.comp_def] using
    (tendsto_inv_atTop_zero.comp escapes)

private def D (z : ℂ) := 1 - 4 * z + 2 * z ^ 2
private def B (z : ℂ) := 1 - 2 * z ^ 2

private theorem d_zero : D 0 = 1 := by norm_num [D]
private theorem b_zero : B 0 = 1 := by norm_num [B]

/-- With t = −x/y and u = 1/x we have t² = u/D(u). The derivative of
u ↦ u/D(u) at zero is one, so u is an analytic function of t near infinity. -/
private theorem inv_germ : Germ (infinity W) reciprocal := by
  have hz : reciprocal (infinity W) = 0 := inv_zero
  refine Germ.inverse (g := fun z => z / D z) reciprocal_cont ?_ ?_ ?_
  · rw [hz]
    exact analyticAt_id.div (show AnalyticAt ℂ D 0 by unfold D; fun_prop)
      (by rw [d_zero]; norm_num)
  · rw [hz]
    have hd := (show AnalyticAt ℂ D 0 by unfold D; fun_prop).differentiableAt.hasDerivAt
    erw [((hasDerivAt_id' (0 : ℂ)).div hd (by rw [d_zero]; norm_num)).deriv, d_zero]
    norm_num
  · exact Eventually.of_forall fun q => by
      change (coordX q)⁻¹ / D (coordX q)⁻¹ = (-coordX q / coordY q) ^ 2
      rw [div_pow, neg_sq, cubic_eq]
      by_cases hx : coordX q = 0
      · simp [hx]
      have e : coordX q ^ 3 - 4 * coordX q ^ 2 + 2 * coordX q =
          coordX q ^ 3 * D (coordX q)⁻¹ := by
        unfold D
        field_simp
      rw [e, div_mul_eq_div_div]
      congr 1
      field_simp

/-- A reciprocal expression for the image abscissa tending to zero suffices
for continuity into the one-point compactification. -/
private theorem pole_cont {p : Curve W} {u : Curve W → ℂ}
    (hp : rationalIsogeny p = infinity W) (hu : Tendsto u (𝓝 p) (𝓝 0))
    (he : ∀ᶠ q in 𝓝 p, rationalIsogeny q = infinity W ∨ coordX (rationalIsogeny q) * u q = 1) :
    ContinuousAt rationalIsogeny p := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  change Tendsto (fun q => (rationalIsogeny q).val) (𝓝 p) (𝓝 (rationalIsogeny p).val)
  rw [hp]
  change Tendsto _ _ (𝓝 (∞ : OnePoint (ℂ × ℂ)))
  apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
  intro K hK
  obtain ⟨b, hb⟩ := (hK.2.image (show Continuous (fun z : ℂ × ℂ => ‖z.1‖) by fun_prop)).bddAbove
  have hlim : Tendsto (fun q => b * ‖u q‖) (𝓝 p) (𝓝 0) := by
    simpa using hu.norm.const_mul b
  filter_upwards [he, hlim.eventually (gt_mem_nhds zero_lt_one)] with q hq hl
  rcases hq with hq | hq
  · right
    rw [hq]
    rfl
  generalize rationalIsogeny q = r' at hq ⊢
  obtain ⟨r', h⟩ := r'
  induction r' using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe z =>
    refine Or.inl ⟨z, ?_, rfl⟩
    intro hm
    have hle : ‖z.1‖ ≤ b := hb (mem_image_of_mem _ hm)
    change z.1 * u q = 1 at hq
    have h1 := congrArg norm hq
    rw [norm_mul, norm_one] at h1
    exact (show b * ‖u q‖ < 1 from hl).not_ge (h1 ▸ mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-! ### Continuity at both poles and analytic expressions in local coordinates -/

/-- At infinity the image parameter extends as −t D(u)/(2c B(u)). -/
private theorem at_infinity : ContinuousAt rationalIsogeny (infinity W) ∧
    Germ (infinity W) (parameter ∘ rationalIsogeny) := by
  have hz : reciprocal (infinity W) = 0 := inv_zero
  have ha : ContinuousAt (fun q => D (reciprocal q)) (infinity W) := by
    have := reciprocal_cont
    unfold D
    fun_prop
  have hb : ContinuousAt (fun q => B (reciprocal q)) (infinity W) := by
    have := reciprocal_cont
    unfold B
    fun_prop
  have hA : D (reciprocal (infinity W)) ≠ 0 := by rw [hz, d_zero]; norm_num
  have hB : B (reciprocal (infinity W)) ≠ 0 := by rw [hz, b_zero]; norm_num
  constructor
  · have hu := (reciprocal_cont.const_mul (-2)).div ha hA
    refine pole_cont (u := fun q => -2 * reciprocal q / D (reciprocal q))
      rationalIsogeny_infinity ?_ ?_
    · simpa only [Pi.div_apply, hz, mul_zero, zero_div] using! hu.tendsto
    filter_upwards [ha.eventually_ne hA] with q hq
    obtain ⟨q, h⟩ := q
    induction q using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe q =>
      obtain ⟨x, y⟩ := q
      change W.toAffine.Equation x y at h
      change rationalIsogeny (affine W x y h) = _ ∨ _
      by_cases hx : x = 0
      · subst x
        exact Or.inl (rationalIsogeny_kernel _)
      right
      change coordX (rationalIsogeny (affine W x y h)) * (-2 * x⁻¹ / D x⁻¹) = 1
      rw [rationalIsogeny_affine _ hx]
      change isoX x * (-2 * x⁻¹ / D x⁻¹) = 1
      change D x⁻¹ ≠ 0 at hq
      rw [← mul_div_assoc, div_eq_iff hq]
      unfold isoX D
      field_simp
  obtain ⟨g, hg, he⟩ := inv_germ
  refine ⟨fun t => -t * D (g t) / (2 * c * B (g t)), ?_, ?_⟩
  · have hn : 2 * c * B (g (localCoord (infinity W) (infinity W))) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero c_ne) (he.self_of_nhds ▸ hB)
    exact (analyticAt_id.neg.mul (show AnalyticAt ℂ (fun t => D (g t)) _ by
      unfold D; fun_prop)).div (by unfold B; fun_prop) hn
  filter_upwards [he, hb.eventually_ne hB] with q hq hn
  rw [← hq, Function.comp_apply]
  obtain ⟨q, h⟩ := q
  induction q using OnePoint.rec with
  | infty =>
    change -(0 : ℂ) / 0 = -(-0 / 0) * D _ / _
    simp
  | coe q =>
    obtain ⟨x, y⟩ := q
    change W.toAffine.Equation x y at h
    change parameter (rationalIsogeny (affine W x y h)) =
      -(-x / y) * D x⁻¹ / (2 * c * B x⁻¹)
    by_cases hx : x = 0
    · subst x
      rw [rationalIsogeny_kernel]
      change -(0 : ℂ) / 0 = _
      simp
    rw [rationalIsogeny_affine _ hx]
    change -isoX x / (c * ((x ^ 2 - 2) * y / x ^ 2)) = _
    change B x⁻¹ ≠ 0 at hn
    have he' : x ^ 2 - 2 = x ^ 2 * B x⁻¹ := by unfold B; field_simp
    rw [he']
    by_cases hy : y = 0
    · simp [hy]
    unfold isoX D
    field_simp [c_ne]

/-- At (0,0) the equation cancels the apparent pole in the image
parameter, giving y/(2c(x² − 2)). -/
private theorem at_kernel (h : W.toAffine.Equation 0 0) :
    ContinuousAt rationalIsogeny (affine W 0 0 h) ∧
      Germ (affine W 0 0 h) (parameter ∘ rationalIsogeny) := by
  obtain ⟨hx, _⟩ := affine_cont h
  have ha : ContinuousAt (fun q : Curve W => coordX q ^ 2 - 4 * coordX q + 2)
      (affine W 0 0 h) := by fun_prop
  have hA : (0 : ℂ) ^ 2 - 4 * 0 + 2 ≠ 0 := by norm_num
  constructor
  · have hu := (hx.const_mul (-2)).div ha hA
    refine pole_cont (u := fun q => -2 * coordX q / (coordX q ^ 2 - 4 * coordX q + 2))
      (rationalIsogeny_kernel h) ?_ ?_
    · have hz : coordX (affine W 0 0 h) = 0 := rfl
      simpa only [Pi.div_apply, hz, mul_zero, zero_div] using! hu.tendsto
    filter_upwards [affine_eventually h, ha.eventually_ne hA] with q hq he
    obtain ⟨u, v, H, rfl⟩ := hq
    by_cases hu : u = 0
    · subst u
      exact Or.inl (rationalIsogeny_kernel _)
    right
    rw [rationalIsogeny_affine _ hu]
    change isoX u * (-2 * u / (u ^ 2 - 4 * u + 2)) = 1
    change u ^ 2 - 4 * u + 2 ≠ 0 at he
    unfold isoX
    rw [← mul_div_assoc, div_eq_iff he]
    field_simp
  obtain ⟨g, hg, he⟩ := (affine_germs h).1
  have hl : localCoord (affine W 0 0 h) = coordY := by
    simp only [affine, localCoord, OnePoint.elim_some, Fy, coefficients.2.2.1]
    simp
  have hb := (hx.pow 2).sub_const 2
  have hB : (0 : ℂ) ^ 2 - 2 ≠ 0 := by norm_num
  refine ⟨fun z => z / (2 * c * (g z ^ 2 - 2)), analyticAt_id.div (by fun_prop) ?_, ?_⟩
  · rw [← he.self_of_nhds]
    exact mul_ne_zero (mul_ne_zero two_ne_zero c_ne) hB
  filter_upwards [affine_eventually h, he, ha.eventually_ne hA, hb.eventually_ne hB]
    with q hq heq hn hne
  rw [← heq, hl, Function.comp_apply]
  obtain ⟨u, v, H, rfl⟩ := hq
  change parameter (rationalIsogeny (affine W u v H)) = v / (2 * c * (u ^ 2 - 2))
  by_cases hu : u = 0
  · subst u
    obtain rfl := zero_ordinate H
    rw [rationalIsogeny_kernel]
    change -(0 : ℂ) / 0 = _
    simp
  rw [rationalIsogeny_affine _ hu]
  change -isoX u / (c * ((u ^ 2 - 2) * v / u ^ 2)) = _
  change u ^ 2 - 4 * u + 2 ≠ 0 at hn
  change u ^ 2 - 2 ≠ 0 at hne
  have hv : v ≠ 0 := by
    intro e
    apply mul_ne_zero hu hn
    linear_combination -((equation u v).mp H) + v * e
  unfold isoX
  field_simp [c_ne]
  linear_combination -((equation u v).mp H)

/-- This includes the other two affine points with y = 0 and both
choices of target coordinate, including where the image ordinate vanishes. -/
private theorem at_ordinary {x y : ℂ} (h : W.toAffine.Equation x y) (hx : x ≠ 0) :
    ContinuousAt rationalIsogeny (affine W x y h) ∧
      Germ (affine W x y h) (localCoord (rationalIsogeny (affine W x y h)) ∘ rationalIsogeny) := by
  obtain ⟨hu, hv⟩ := affine_cont h
  have hn := hu.eventually_ne hx
  constructor
  · apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    have h1 : ContinuousAt (fun q : Curve W => isoX (coordX q)) (affine W x y h) := by
      unfold isoX
      exact (by fun_prop : ContinuousAt (fun q : Curve W =>
        -(coordX q ^ 2 - 4 * coordX q + 2)) _).div (hu.const_mul 2) (mul_ne_zero two_ne_zero hx)
    have h2 : ContinuousAt (fun q : Curve W => isoY (coordX q) (coordY q)) (affine W x y h) :=
      ((((hu.pow 2).sub_const 2).mul hv).div (hu.pow 2) (pow_ne_zero 2 hx)).const_mul _
    apply (OnePoint.continuous_coe.continuousAt.comp
      (h1.prodMk_nhds h2)).congr_of_eventuallyEq
    filter_upwards [affine_eventually h, hn] with q hq hne
    obtain ⟨u, v, H, rfl⟩ := hq
    change u ≠ 0 at hne
    change (rationalIsogeny (affine W u v H)).val = _
    rw [rationalIsogeny_affine H hne]
    rfl
  obtain ⟨⟨f, hf, ef⟩, g, hg, eg⟩ := affine_germs h
  have hf0 : f (localCoord (affine W x y h) (affine W x y h)) ≠ 0 :=
    by rw [← ef.self_of_nhds]; exact hx
  have hX : Germ (affine W x y h) (coordX ∘ rationalIsogeny) := by
    refine ⟨fun z => isoX (f z), ?_, ?_⟩
    · unfold isoX
      exact (by fun_prop : AnalyticAt ℂ (fun z => -(f z ^ 2 - 4 * f z + 2)) _).div
        (by fun_prop) (mul_ne_zero two_ne_zero hf0)
    filter_upwards [affine_eventually h, hn, ef] with q hq hne e
    rw [← e]
    obtain ⟨u, v, H, rfl⟩ := hq
    change u ≠ 0 at hne
    rw [Function.comp_apply, rationalIsogeny_affine H hne]
    rfl
  have hY : Germ (affine W x y h) (coordY ∘ rationalIsogeny) := by
    refine ⟨fun z => isoY (f z) (g z), ?_, ?_⟩
    · unfold isoY
      exact analyticAt_const.mul ((by fun_prop :
        AnalyticAt ℂ (fun z => (f z ^ 2 - 2) * g z) _).div (hf.pow 2) (pow_ne_zero 2 hf0))
    filter_upwards [affine_eventually h, hn, ef, eg] with q hq hne e e'
    rw [← e, ← e']
    obtain ⟨u, v, H, rfl⟩ := hq
    change u ≠ 0 at hne
    rw [Function.comp_apply, rationalIsogeny_affine H hne]
    rfl
  rw [rationalIsogeny_affine _ hx]
  simp only [localCoord, affine, OnePoint.elim_some]
  split_ifs
  · exact hY
  · exact hX

theorem rationalIsogeny_holomorphic : HolomorphicInCharts rationalIsogeny := by
  have H (p : Curve W) : ContinuousAt rationalIsogeny p ∧
      Germ p (localCoord (rationalIsogeny p) ∘ rationalIsogeny) := by
    obtain ⟨p, h⟩ := p
    induction p using OnePoint.rec with
    | infty => exact at_infinity
    | coe p =>
      obtain ⟨x, y⟩ := p
      change W.toAffine.Equation x y at h
      by_cases hx : x = 0
      · subst x
        obtain rfl := zero_ordinate h
        change ContinuousAt rationalIsogeny (affine W 0 0 h) ∧
          Germ _ (localCoord (rationalIsogeny (affine W 0 0 h)) ∘ rationalIsogeny)
        rw [rationalIsogeny_kernel]
        exact at_kernel _
      exact at_ordinary h hx
  exact ⟨continuous_iff_continuousAt.mpr fun p => (H p).1, fun p => (H p).2⟩

theorem rationalIsogeny_endomorphism : CurveEndomorphism rationalIsogeny :=
  ⟨rationalIsogeny_infinity, rationalIsogeny_holomorphic, rationalIsogeny_add⟩

/-- The two-torsion point with x = 2 + √2 maps to a different nonzero
two-torsion point, which no integer multiple of the original point can do. -/
theorem rationalIsogeny_nonintegral : Nonintegral rationalIsogeny := by
  have ha : (r : ℂ) ^ 2 - 4 * r + 2 = 0 := by
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    simp only [r, Complex.ofReal_add, Complex.ofReal_ofNat]
    linear_combination hs
  have hr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r_pos.ne'
  have h : W.toAffine.Equation (r : ℂ) 0 := by
    rw [equation]
    linear_combination -(r : ℂ) * ha
  let P := Point.mk h
  have h2 : P + P = 0 := Point.add_self_of_Y_eq (by rw [neg_y, neg_zero])
  intro n
  refine ⟨affine W r 0 h, ?_⟩
  intro e
  have he := congrArg (geometricEquiv W) e
  rw [rationalIsogeny_affine _ hr, geometricMul, Equiv.apply_symm_apply] at he
  change Point.mk (rationalIsogeny_eq_on_curve h hr) = n • P at he
  have heven (m : ℤ) : (m + m) • P = 0 := by
    rw [add_zsmul, ← zsmul_add, h2, zsmul_zero]
  rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [heven] at he
    exact Point.some_ne_zero _ he
  · rw [two_mul, add_zsmul, heven, zero_add, one_zsmul] at he
    simp only [P, Point.mk, Point.some.injEq] at he
    exact hr (he.1.symm.trans (by simp [isoX, ha]))

/-! ### The quadratic relation, by duplication on the original cubic -/

private theorem double_coords {x y : ℂ} (h : W.toAffine.Equation x y)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    let m := (3 * x ^ 2 - 8 * x + 2) / (2 * y)
    isoX (isoX x) = m ^ 2 + 4 - x - x ∧
    isoY (isoX x) (isoY x y) = m * (isoX (isoX x) - x) + y := by
  have he : y ^ 2 = x * (x ^ 2 - 4 * x + 2) := by rw [(equation x y).mp h]; ring
  have ha : x ^ 2 - 4 * x + 2 ≠ 0 := by
    intro e
    exact pow_ne_zero 2 hy (he.trans (by rw [e, mul_zero]))
  have hX : isoX (isoX x) = (x ^ 2 - 2) ^ 2 / (4 * y ^ 2) := by
    rw [he]
    unfold isoX
    field_simp
    ring
  have hY : isoY (isoX x) (isoY x y) =
      -((x ^ 2 - 4 * x + 2) ^ 2 - 8 * x ^ 2) * (x ^ 2 - 2) / (8 * y ^ 3) := by
    change c * ((isoX x ^ 2 - 2) * (c * ((x ^ 2 - 2) * y / x ^ 2)) / isoX x ^ 2) = _
    rw [← mul_div_assoc, mul_left_comm (isoX x ^ 2 - 2) c, ← mul_assoc c c, ← sq, c_sq]
    unfold isoX
    generalize x ^ 2 - 4 * x + 2 = a at he ha ⊢
    field_simp
    ring_nf
    simp only [show y ^ 4 = (x * a) ^ 2 by rw [← he]; ring]
    ring
  dsimp only
  rw [hX, hY]
  constructor
  · rw [div_pow, mul_pow]
    field_simp
    rw [he]
    ring
  · field_simp
    ring_nf
    simp only [show y ^ 4 = (x * (x ^ 2 - 4 * x + 2)) ^ 2 by rw [← he]; ring, he]
    ring

private theorem twice_onPoints (P : Pt) : onPoints (onPoints P) = -(P + P) := by
  cases P with
  | zero => rfl
  | some x y h =>
    by_cases hy : y = 0
    · subst y
      rw [Point.add_self_of_Y_eq (by rw [neg_y, neg_zero]), neg_zero]
      by_cases hx : x = 0
      · subst x
        rw [on_kernel]
        rfl
      have hA : x ^ 2 - 4 * x + 2 = 0 := by
        apply mul_left_cancel₀ hx
        linear_combination -((equation _ _).mp h.1)
      rw [on_some _ hx]
      have H := rationalIsogeny_eq_on_curve h.1 hx
      have he : isoX x = 0 := by simp [isoX, hA]
      rw [he] at H
      have hh : Point.mk (rationalIsogeny_eq_on_curve h.1 hx) = Point.mk H := by
        simp only [Point.mk, he]
      rw [hh]
      exact on_kernel _
    have hx : x ≠ 0 := by
      rintro rfl
      exact hy (zero_ordinate h.1)
    have hx' : isoX x ≠ 0 := by
      have hA : x ^ 2 - 4 * x + 2 ≠ 0 := by
        intro e
        apply pow_ne_zero 2 hy
        linear_combination (equation _ _).mp h.1 + x * e
      exact div_ne_zero (neg_ne_zero.mpr hA) (mul_ne_zero two_ne_zero hx)
    have hn : y ≠ W.toAffine.negY x y := by
      rw [neg_y]
      intro e
      apply hy
      linear_combination e / 2
    have hm : W.toAffine.slope x x y y = (3 * x ^ 2 - 8 * x + 2) / (2 * y) := by
      rw [slope_of_Y_ne rfl hn, neg_y, coefficients.1, coefficients.2.1, coefficients.2.2.2.1]
      congr 1 <;> ring
    rw [on_some _ hx, Point.mk, on_some _ hx', Point.add_self_of_Y_ne' hn, neg_neg]
    simp only [Point.mk, Point.some.injEq, negAddY, addX, hm, coefficients.1,
      coefficients.2.1, zero_mul, add_zero, sub_neg_eq_add]
    obtain ⟨hX, hY⟩ := double_coords h.1 hx hy
    exact ⟨hX, by rw [hY, hX]⟩

theorem rationalIsogeny_square (p : Curve W) :
    rationalIsogeny (rationalIsogeny p) = geometricMul (-2) p := by
  apply (geometricEquiv W).injective
  simpa only [onPoints, geometricMul, Equiv.apply_symm_apply, Equiv.symm_apply_apply,
    neg_smul, two_smul] using twice_onPoints (geometricEquiv W p)

/-! ### The real period via the two bare-curve cycle theorems -/

open QuadraticPi FinitePrimes

theorem R_ridout_of_rational_isogeny :
    ReducedRidoutBound R ∧ RidoutBound R ∧ SUnitRidoutBound R ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound R b ∧ fixedBaseExponent R b = 1) := by
  refine paper_cycle_ridout_of_bare_curve E rationalIsogeny rationalIsogeny_endomorphism
    rationalIsogeny_nonintegral 1 one_ne_zero R R_pos.ne' loop loop_closed loop_admissible ?_
  simpa only [scaledIntegral, Rat.cast_one, one_mul, integral] using loop_integral

theorem R_main_of_rational_isogeny :
    Irrational R ∧ irrationalityExponent R = 2 ∧ EventualLowerBound R := by
  refine paper_cycle_main_of_bare_curve E rationalIsogeny rationalIsogeny_endomorphism
    rationalIsogeny_nonintegral 1 one_ne_zero R R_pos.ne' loop loop_closed loop_admissible ?_
  simpa only [scaledIntegral, Rat.cast_one, one_mul, integral] using loop_integral

end CmPeriodsRidout.CurveBridge.SqrtTwo
