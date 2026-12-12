import CmPeriodsRidout.CurveCover
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

/-!
# Addition for the Weierstrass parametrization

Work first on ordinary secants in short coordinates. Translating the two
arguments in opposite directions has zero derivative on both coordinates
of the chord sum. A common auxiliary secant then compares increments even
when the original pair is exceptional. Connectedness and surjectivity
determine the increment globally, using Mathlib's group law throughout.
-/

noncomputable section
namespace CmPeriodsRidout.CurveBridge

open Filter Set Topology QuadraticPi.LemniscateDifferential
open WeierstrassCurve.Affine
open scoped OnePoint

variable {W : WeierstrassCurve ℂ} {L : PeriodPair}

/-- Identification with Mathlib's nonsingular points, preserving the two
affine coordinates and sending infinity to the group identity. -/
def geometricEquiv (W : WeierstrassCurve ℂ) [W.IsElliptic] : Curve W ≃ W.toAffine.Point where
  toFun
    | ⟨∞, _⟩ => .zero
    | ⟨OnePoint.some (x, y), h⟩ => .mk (x := x) (y := y) h
  invFun
    | .zero => infinity W
    | .some x y h => affine W x y h.1
  left_inv := by
    rintro ⟨p, hp⟩
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p => rcases p with ⟨x, y⟩; rfl
  right_inv := by rintro (_ | _) <;> rfl

private def slopeS (x y u v : ℂ) := (y - v) / (x - u)
private def chordX (x y u v : ℂ) := slopeS x y u v ^ 2 - x - u
private def chordY (x y u v : ℂ) := slopeS x y u v * (x - chordX x y u v) - y

/-- Polarization of the short cubic. -/
private theorem secant_id (x y u v A B : ℂ) (hx : y ^ 2 = x ^ 3 + A * x + B)
    (hu : v ^ 2 = u ^ 3 + A * u + B) (hne : x ≠ u) :
    slopeS x y u v * (y + v) = x ^ 2 + x * u + u ^ 2 + A := by
  unfold slopeS
  rw [div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.mpr hne)]
  linear_combination hx - hu

/-- Differentiating in the direction (1,−1) makes the secant slope
derivative exactly the difference of the abscissas. -/
private theorem chord_derivatives {x y u v : ℂ → ℂ} {t A B : ℂ}
    (dx : HasDerivAt x (2 * y t) t) (dy : HasDerivAt y (3 * x t ^ 2 + A) t)
    (du : HasDerivAt u (-(2 * v t)) t) (dv : HasDerivAt v (-(3 * u t ^ 2 + A)) t)
    (hx : y t ^ 2 = x t ^ 3 + A * x t + B) (hu : v t ^ 2 = u t ^ 3 + A * u t + B)
    (hne : x t ≠ u t) :
    HasDerivAt (fun s => chordX (x s) (y s) (u s) (v s)) 0 t ∧
    HasDerivAt (fun s => chordY (x s) (y s) (u s) (v s)) 0 t := by
  let m := slopeS (x t) (y t) (u t) (v t)
  have hm : m * (x t - u t) = y t - v t := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  have hp : m * (y t + v t) = x t ^ 2 + x t * u t + u t ^ 2 + A :=
    secant_id _ _ _ _ _ _ hx hu hne
  have dm : HasDerivAt (fun s => slopeS (x s) (y s) (u s) (v s)) (x t - u t) t := by
    convert (dy.sub dv).div (dx.sub du) (sub_ne_zero.mpr hne) using 1
    · rfl
    simp only [Pi.sub_apply]
    rw [eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne))]
    linear_combination 2 * (x t - u t) * hp - 2 * (y t + v t) * hm
  have dX : HasDerivAt (fun s => chordX (x s) (y s) (u s) (v s)) 0 t := by
    convert ((dm.pow 2).sub dx).sub du using 1
    · rfl
    change (0 : ℂ) = (2 : ℕ) * m ^ (2 - 1 : ℕ) * (x t - u t) - 2 * y t - -(2 * v t)
    linear_combination -2 * hm
  refine ⟨dX, ?_⟩
  convert (dm.mul (dx.sub dX)).sub dy using 1
  · rfl
  change (0 : ℂ) = (x t - u t) * (x t - (m ^ 2 - x t - u t)) +
    m * (2 * y t - 0) - (3 * x t ^ 2 + A)
  linear_combination m * hm - hp

private def halfP (L : PeriodPair) (z : ℂ) := L.derivWeierstrassP z / 2

private theorem short_data {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (2 * halfP L z) z ∧
    HasDerivAt (halfP L) (3 * L.weierstrassP z ^ 2 + -(L.g₂ / 4)) z ∧
    halfP L z ^ 2 = L.weierstrassP z ^ 3 + -(L.g₂ / 4) * L.weierstrassP z + -(L.g₃ / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [L.deriv_weierstrassP, halfP, mul_div_cancel₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
      using (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  · rw [← sub_eq_add_neg]
    exact hasDerivAt_half_derivWeierstrassP L z hz
  · unfold halfP
    linear_combination L.derivWeierstrassP_sq z hz / 4

private theorem locally_constant_of_zero {f : ℂ → ℂ}
    (hd : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt f 0 t) : ∀ᶠ t in 𝓝 (0 : ℂ), f t = f 0 := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp hd
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) r).isPreconnected
    (fun _ hu => (h hu).differentiableAt.differentiableWithinAt)
    (fun _ hu => (h hu).deriv) ht (Metric.mem_ball_self hr)

variable [W.IsElliptic]

private def P (h : Normalized W L) (z : ℂ) := geometricEquiv W (project h z)

private theorem P_zero (h : Normalized W L) : P h 0 = 0 := by
  rw [P, project_mem h (zero_mem _)]
  rfl

private theorem P_eq (h : Normalized W L) (z w : ℂ) :
    P h z = P h w ↔ w - z ∈ L.lattice :=
  (geometricEquiv W).injective.eq_iff.trans (project_eq_iff h z w)

private theorem P_zero_iff (h : Normalized W L) (z : ℂ) : P h z = 0 ↔ z ∈ L.lattice := by
  rw [← P_zero h, eq_comm, P_eq, sub_zero]

/-- Transform a short secant back to the original Weierstrass equation. -/
private theorem chord_formula (h : Normalized W L) {z w : ℂ} (hz : z ∉ L.lattice)
    (hw : w ∉ L.lattice) (hne : L.weierstrassP z ≠ L.weierstrassP w) :
    let a := chordX (L.weierstrassP z) (halfP L z) (L.weierstrassP w) (halfP L w) - shift W
    let b := chordY (L.weierstrassP z) (halfP L z) (L.weierstrassP w) (halfP L w) -
      (W.a₁ * a + W.a₃) / 2
    ∃ hp : W.toAffine.Nonsingular a b, P h z + P h w = Point.some a b hp := by
  have hx : X W L z ≠ X W L w := fun e => hne (sub_left_inj.mp e)
  let m := slopeS (L.weierstrassP z) (halfP L z) (L.weierstrassP w) (halfP L w)
  have hm : W.toAffine.slope (X W L z) (X W L w) (Y W L z) (Y W L w) = m - W.a₁ / 2 := by
    rw [slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
    have hd : m * (L.weierstrassP z - L.weierstrassP w) = halfP L z - halfP L w :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
    unfold halfP at hd
    unfold Y X
    linear_combination -hd
  have ex : W.toAffine.addX (X W L z) (X W L w) (m - W.a₁ / 2) =
      chordX (L.weierstrassP z) (halfP L z) (L.weierstrassP w) (halfP L w) - shift W := by
    unfold addX chordX X shift
    dsimp only [WeierstrassCurve.toAffine, m]
    ring
  have ey : W.toAffine.addY (X W L z) (X W L w) (Y W L z) (m - W.a₁ / 2) =
      chordY (L.weierstrassP z) (halfP L z) (L.weierstrassP w) (halfP L w) -
        (W.a₁ * (chordX (L.weierstrassP z) (halfP L z) (L.weierstrassP w) (halfP L w) -
          shift W) + W.a₃) / 2 := by
    rw [addY, negY, negAddY, ex]
    unfold chordY Y X
    dsimp only [WeierstrassCurve.toAffine, m, halfP]
    ring
  rw [P, P, project_off h hz, project_off h hw]
  change ∃ hp : W.toAffine.Nonsingular _ _, Point.some _ _ (equation_iff_nonsingular.mp
    (coordinates h hz)) + Point.some _ _ (equation_iff_nonsingular.mp (coordinates h hw)) =
    Point.some _ _ hp
  rw [Point.add_of_X_ne hx]
  generalize_proofs
  rename_i hns
  simp only [hm, ex, ey] at hns ⊢
  exact ⟨hns, trivial⟩

private theorem secant_constant (h : Normalized W L) {z w : ℂ} (hz : z ∉ L.lattice)
    (hw : w ∉ L.lattice) (hne : L.weierstrassP z ≠ L.weierstrassP w) :
    ∀ᶠ t in 𝓝 (0 : ℂ), P h (z + t) + P h (w - t) = P h z + P h w := by
  let x (t : ℂ) := L.weierstrassP (z + t)
  let y (t : ℂ) := halfP L (z + t)
  let u (t : ℂ) := L.weierstrassP (w - t)
  let v (t : ℂ) := halfP L (w - t)
  let a (t : ℂ) := chordX (x t) (y t) (u t) (v t)
  let b (t : ℂ) := chordY (x t) (y t) (u t) (v t)
  have hz' : Tendsto (fun t => z + t) (𝓝 (0 : ℂ)) (𝓝 z) := by
    simpa using (show ContinuousAt (fun t : ℂ => z + t) 0 by fun_prop).tendsto
  have hw' : Tendsto (fun t => w - t) (𝓝 (0 : ℂ)) (𝓝 w) := by
    simpa using (show ContinuousAt (fun t : ℂ => w - t) 0 by fun_prop).tendsto
  have hx : ContinuousAt x 0 := by
    simpa only [ContinuousAt, x, add_zero] using!
      (L.analyticOnNhd_weierstrassP z hz).continuousAt.tendsto.comp hz'
  have hu : ContinuousAt u 0 := by
    simpa only [ContinuousAt, u, sub_zero] using!
      (L.analyticOnNhd_weierstrassP w hw).continuousAt.tendsto.comp hw'
  have reg : ∀ᶠ t in 𝓝 (0 : ℂ), z + t ∉ L.lattice ∧ w - t ∉ L.lattice ∧ x t ≠ u t :=
    (hz'.eventually (L.isClosed_lattice.isOpen_compl.eventually_mem hz)).and
      ((hw'.eventually (L.isClosed_lattice.isOpen_compl.eventually_mem hw)).and
        (((hx.sub hu).eventually_ne (sub_ne_zero.mpr (by simpa [x, u] using hne))).mono
          fun _ hn => sub_ne_zero.mp hn))
  have hd : ∀ᶠ t in 𝓝 (0 : ℂ), HasDerivAt a 0 t ∧ HasDerivAt b 0 t := by
    filter_upwards [reg] with t ht
    obtain ⟨dx, dy, hxy⟩ := short_data ht.1
    obtain ⟨du, dv, huv⟩ := short_data ht.2.1
    have dp := (hasDerivAt_id' t).const_add z
    have dn := (hasDerivAt_id' t).const_sub w
    refine chord_derivatives (x := x) (y := y) (u := u) (v := v)
      (A := -(L.g₂ / 4)) (B := -(L.g₃ / 4)) ?_ ?_ ?_ ?_ hxy huv ht.2.2
    · simpa only [mul_one] using! dx.comp t dp
    · simpa only [mul_one] using! dy.comp t dp
    · simpa only [mul_neg, mul_one] using! du.comp t dn
    · simpa only [mul_neg, mul_one] using! dv.comp t dn
  filter_upwards [reg, locally_constant_of_zero (hd.mono fun _ ht => ht.1),
    locally_constant_of_zero (hd.mono fun _ ht => ht.2)] with t ht ha hb
  obtain ⟨hp, ep⟩ := chord_formula h ht.1 ht.2.1 ht.2.2
  obtain ⟨hq, eq⟩ := chord_formula h hz hw hne
  rw [ep, eq]
  simp only [a, b, x, y, u, v, add_zero, sub_zero] at ha hb
  simp only [ha, hb]

/-- A common third abscissa removes every exception to the secant
calculation as long as the two starting points are finite. -/
private theorem increments (h : Normalized W L) {z w : ℂ} (hz : z ∉ L.lattice)
    (hw : w ∉ L.lattice) :
    ∀ᶠ t in 𝓝 (0 : ℂ), P h (z + t) - P h z = P h (w + t) - P h w := by
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ({L.weierstrassP z, L.weierstrassP w} : Finset ℂ)
  obtain ⟨p, hp, he⟩ := wp_onto L c
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  filter_upwards [secant_constant h hz hp (by rw [he]; exact Ne.symm hc.1),
    secant_constant h hw hp (by rw [he]; exact Ne.symm hc.2)] with t ht hu
  rw [eq_sub_iff_add_eq.mpr ht, eq_sub_iff_add_eq.mpr hu]
  abel

/-- A fixed translation has constant group difference on the complement
of the two pole sets. -/
private theorem difference_eq (h : Normalized W L) (s : ℂ) {z w : ℂ}
    (hz : z ∉ L.lattice) (hzs : z + s ∉ L.lattice)
    (hw : w ∉ L.lattice) (hws : w + s ∉ L.lattice) :
    P h (z + s) - P h z = P h (w + s) - P h w := by
  let U := ((L.lattice : Set ℂ) ∪ (fun t => t + s) ⁻¹' (L.lattice : Set ℂ))ᶜ
  have hc : (L.lattice : Set ℂ).Countable := countable_of_Lindelof_of_discrete (X := L.lattice)
  have hu : IsPreconnected U :=
    ((hc.union (hc.preimage (add_left_injective s))).isConnected_compl_of_one_lt_rank (by simp)).2
  let _ : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hu
  let f (t : U) := P h (t.val + s) - P h t.val
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have hv : t.val ∉ L.lattice ∧ t.val + s ∉ L.lattice := not_or.mp t.property
    have ht : Tendsto (fun u : U => u.val - t.val) (𝓝 t) (𝓝 0) := by
      simpa using (show ContinuousAt (fun u : U => u.val - t.val) t by fun_prop).tendsto
    filter_upwards [ht.eventually (increments h hv.2 hv.1)] with u he
    rw [show t.val + s + (u.val - t.val) = u.val + s by abel, add_sub_cancel] at he
    unfold f
    rw [sub_eq_iff_eq_add.mp he]
    abel
  exact hf.apply_eq_of_preconnectedSpace ⟨z, not_or.mpr ⟨hz, hzs⟩⟩ ⟨w, not_or.mpr ⟨hw, hws⟩⟩

/-- If the common difference is P(w), evaluate it starting at w − s.
Unless w − s is a period this would give P(w − s) = 0, a contradiction. -/
private theorem finite_difference (h : Normalized W L) {z s : ℂ}
    (hz : z ∉ L.lattice) (hzs : z + s ∉ L.lattice) :
    P h (z + s) - P h z = P h s := by
  by_cases hs : s ∈ L.lattice
  · rw [(P_zero_iff h s).mpr hs, sub_eq_zero, eq_comm, P_eq, add_sub_cancel_left]
    exact hs
  obtain ⟨w, hw⟩ := ((geometricEquiv W).surjective.comp (project_surjective h))
    (P h (z + s) - P h z)
  change P h w = _ at hw
  have hn : w ∉ L.lattice := by
    intro hm
    have he := (P_eq h z (z + s)).mp (sub_eq_zero.mp
      (hw.symm.trans ((P_zero_iff h w).mpr hm))).symm
    exact hs (by simpa using he)
  rw [← hw, eq_comm, P_eq]
  by_contra hws
  have he := difference_eq h s hz hzs hws (by rwa [sub_add_cancel])
  rw [← hw, sub_add_cancel] at he
  exact hws ((P_zero_iff h _).mp (sub_eq_self.mp he.symm))

/-- The addition theorem for the Weierstrass coordinates, in the original
equation with Mathlib's chord-and-tangent group law. -/
theorem project_add_point (h : Normalized W L) (z w : ℂ) :
    geometricEquiv W (project h (z + w)) =
      geometricEquiv W (project h z) + geometricEquiv W (project h w) := by
  have hc : (L.lattice : Set ℂ).Countable := countable_of_Lindelof_of_discrete (X := L.lattice)
  have ht (s : ℂ) : ((fun t => t + s) ⁻¹' (L.lattice : Set ℂ)).Countable :=
    hc.preimage (add_left_injective s)
  obtain ⟨t, ht'⟩ := ((hc.union ((ht z).union (ht (z + w)))).isConnected_compl_of_one_lt_rank
    (by simp)).1
  have hn : t ∉ L.lattice ∧ t + z ∉ L.lattice ∧ t + (z + w) ∉ L.lattice :=
    ⟨(not_or.mp ht').1, not_or.mp (not_or.mp ht').2⟩
  change P h (z + w) = P h z + P h w
  rw [← finite_difference h hn.1 hn.2.2, ← finite_difference h hn.1 hn.2.1,
    ← finite_difference h hn.2.1 (show t + z + w ∉ L.lattice by rw [add_assoc]; exact hn.2.2),
    add_assoc]
  abel

/-- Geometric addition transported without choosing a lattice. -/
def geometricAdd (p q : Curve W) : Curve W :=
  (geometricEquiv W).symm (geometricEquiv W p + geometricEquiv W q)

/-- Actual integer multiplication in the geometric group, including
negative integers and zero. -/
def geometricMul (n : ℤ) (p : Curve W) : Curve W :=
  (geometricEquiv W).symm (n • geometricEquiv W p)

theorem project_geometricAdd (h : Normalized W L) (z w : ℂ) :
    project h (z + w) = geometricAdd (project h z) (project h w) := by
  apply (geometricEquiv W).injective
  rw [geometricAdd, Equiv.apply_symm_apply, project_add_point]

/-- The uniformization as an additive homomorphism to Mathlib points. -/
def projectHom (h : Normalized W L) : ℂ →+ W.toAffine.Point where
  toFun z := geometricEquiv W (project h z)
  map_zero' := P_zero h
  map_add' := project_add_point h

theorem project_geometricMul (h : Normalized W L) (n : ℤ) (z : ℂ) :
    project h ((n : ℂ) * z) = geometricMul n (project h z) := by
  apply (geometricEquiv W).injective
  rw [geometricMul, Equiv.apply_symm_apply, ← zsmul_eq_mul]
  exact map_zsmul (projectHom h) n z

end CmPeriodsRidout.CurveBridge
