import CmPeriodsRidout.WeierstrassFibers
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# The topological endpoint

We give the complex points of the Weierstrass cubic their usual topology in
the affine chart, compactified at the unique point at infinity. The topology
and equation are defined before choosing a lattice. Paths use real parameters
with endpoints 0 and 1, so that ordinary real derivatives can be used later.
-/

noncomputable section
namespace CmPeriodsRidout.CurveBridge

open Filter Set Topology
open scoped OnePoint

variable (W : WeierstrassCurve ℂ)

/-- The affine equation and the point at infinity. -/
abbrev Curve := {p : OnePoint (ℂ × ℂ) // p.elim True fun q => W.toAffine.Equation q.1 q.2}

def infinity : Curve W := ⟨∞, trivial⟩

def affine (x y : ℂ) (h : W.toAffine.Equation x y) : Curve W := ⟨↑(x, y), h⟩

def shift : ℂ := (W.a₂ + W.a₁ ^ 2 / 4) / 3
def shortA : ℂ := W.a₄ + W.a₁ * W.a₃ / 2 - 3 * shift W ^ 2
def shortB : ℂ := W.a₆ + W.a₃ ^ 2 / 4 - shortA W * shift W - shift W ^ 3

theorem short_equation (x y : ℂ) : W.toAffine.Equation x y ↔
    (y + (W.a₁ * x + W.a₃) / 2) ^ 2 =
      (x + shift W) ^ 3 + shortA W * (x + shift W) + shortB W := by
  rw [WeierstrassCurve.Affine.equation_iff, ← sub_eq_zero, ← sub_eq_zero (a :=
    (y + (W.a₁ * x + W.a₃) / 2) ^ 2)]
  unfold shortB shortA shift
  ring_nf

/-- Only the two usual Weierstrass invariant identities are inputs. -/
structure Normalized (L : PeriodPair) : Prop where
  g₂ : L.g₂ = -4 * shortA W
  g₃ : L.g₃ = -4 * shortB W

variable {W} {L : PeriodPair}

def X (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.weierstrassP z - shift W

def Y (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  L.derivWeierstrassP z / 2 - (W.a₁ * X W L z + W.a₃) / 2

theorem coordinates (h : Normalized W L) {z : ℂ} (hz : z ∉ L.lattice) :
    W.toAffine.Equation (X W L z) (Y W L z) := by
  rw [short_equation, Y, sub_add_cancel, X, sub_add_cancel]
  have he := L.derivWeierstrassP_sq z hz
  rw [h.g₂, h.g₃] at he
  linear_combination he / 4

open Classical in
def project (h : Normalized W L) (z : ℂ) : Curve W :=
  if hz : z ∈ L.lattice then infinity W else affine W _ _ (coordinates h hz)

theorem project_mem (h : Normalized W L) {z : ℂ} (hz : z ∈ L.lattice) :
    project h z = infinity W := by simp [project, hz]

theorem project_off (h : Normalized W L) {z : ℂ} (hz : z ∉ L.lattice) :
    project h z = affine W _ _ (coordinates h hz) := by simp [project, hz]

theorem project_add (h : Normalized W L) (z : ℂ) (l : L.lattice) :
    project h (z + ↑l) = project h z := by
  have hi := L.lattice.add_mem_iff_left (x := z) l.property
  by_cases hz : z ∈ L.lattice
  · rw [project_mem h (hi.mpr hz), project_mem h hz]
  rw [project_off h (mt hi.mp hz), project_off h hz]
  apply Subtype.ext
  change OnePoint.some (X W L (z + l), Y W L (z + l)) = OnePoint.some (X W L z, Y W L z)
  simp only [Y, X, L.weierstrassP_add_coe, L.derivWeierstrassP_add_coe]

theorem project_eq_iff (h : Normalized W L) (z w : ℂ) :
    project h z = project h w ↔ w - z ∈ L.lattice := by
  refine ⟨fun he => ?_, fun hm => ?_⟩
  · by_cases hz : z ∈ L.lattice <;> by_cases hw : w ∈ L.lattice
    · exact L.lattice.sub_mem hw hz
    · rw [project_mem h hz, project_off h hw] at he
      exact (OnePoint.infty_ne_coe _ (congrArg Subtype.val he)).elim
    · rw [project_off h hz, project_mem h hw] at he
      exact (OnePoint.coe_ne_infty _ (congrArg Subtype.val he)).elim
    rw [project_off h hz, project_off h hw] at he
    have hp : (X W L z, Y W L z) = (X W L w, Y W L w) :=
      OnePoint.coe_injective (congrArg Subtype.val he)
    obtain ⟨hx, hy⟩ := Prod.mk.inj hp
    unfold Y at hy
    rw [hx] at hy
    exact wp_fibers L hz hw (sub_left_inj.mp hx)
      (by linear_combination 2 * hy)
  · simpa only [show z + (w - z) = w by abel] using (project_add h z ⟨w - z, hm⟩).symm

theorem project_surjective (h : Normalized W L) : Function.Surjective (project h) := by
  rintro ⟨p, hp⟩
  induction p using OnePoint.rec with
  | infty => exact ⟨0, project_mem h (zero_mem _)⟩
  | coe q =>
    obtain ⟨x, y⟩ := q
    change W.toAffine.Equation x y at hp
    obtain ⟨z, hz, hx⟩ := wp_onto L (x + shift W)
    have he := L.derivWeierstrassP_sq z hz
    rw [h.g₂, h.g₃, hx] at he
    have hs : L.derivWeierstrassP z ^ 2 = (2 * y + (W.a₁ * x + W.a₃)) ^ 2 := by
      linear_combination he - 4 * (short_equation W x y).mp hp
    have aux (w : ℂ) (hw : w ∉ L.lattice) (hx' : L.weierstrassP w = x + shift W)
        (hy' : L.derivWeierstrassP w = 2 * y + (W.a₁ * x + W.a₃)) :
        project h w = affine W x y hp := by
      rw [project_off h hw]
      apply Subtype.ext
      change OnePoint.some (X W L w, Y W L w) = OnePoint.some (x, y)
      simp only [Y, X, hx', add_sub_cancel_right, hy']
      congr 2
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hy | hy
    · exact ⟨z, aux z hz hx hy⟩
    · exact ⟨-z, aux _ (by simpa using hz) (by rwa [L.weierstrassP_neg])
        (by rw [L.derivWeierstrassP_neg, hy, neg_neg])⟩


theorem continuous_project (h : Normalized W L) : Continuous (project h) := by
  apply continuous_induced_rng.mpr
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ L.lattice
  · rw [continuousAt_iff_punctured_nhds, Function.comp_apply, project_mem h hz]
    change Tendsto _ _ (𝓝 (∞ : OnePoint (ℂ × ℂ)))
    apply OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr
    intro K hK
    obtain ⟨b, hb⟩ := (hK.2.image (show Continuous (fun q : ℂ × ℂ =>
      ‖q.1 + shift W‖) by fun_prop)).bddAbove
    filter_upwards [eventually_off L z, (pole_norm L hz).eventually (eventually_gt_atTop b)]
      with w hw hn
    rw [Function.comp_apply, project_off h hw]
    refine Or.inl ⟨(X W L w, Y W L w), ?_, rfl⟩
    intro hmem
    have he : ‖X W L w + shift W‖ ≤ b := hb (mem_image_of_mem _ hmem)
    exact hn.not_ge (by simpa [X] using he)
  have hx : ContinuousAt (X W L) z :=
    (L.analyticOnNhd_weierstrassP z hz).continuousAt.sub continuousAt_const
  have hy : ContinuousAt (Y W L) z :=
    ((L.analyticOnNhd_derivWeierstrassP z hz).continuousAt.div_const _).sub
      (((continuousAt_const.mul hx).add continuousAt_const).div_const _)
  apply (OnePoint.continuous_coe.continuousAt.comp (hx.prodMk_nhds hy)).congr_of_eventuallyEq
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
  rw [Function.comp_apply, project_off h hw]
  rfl

/-- The actual projection is a covering, by descending to the compact torus. -/
theorem covering (h : Normalized W L) : IsCoveringMap (project h) := by
  let G := L.lattice.toAddSubgroup
  let q : ℂ → ℂ ⧸ G := QuotientAddGroup.mk
  have hq : IsQuotientMap q := QuotientAddGroup.isQuotientMap_mk G
  have hcompact : CompactSpace (ℂ ⧸ G) := by
    have hc := IsZLattice.isCompact_range_of_periodic L.lattice q hq.continuous
      (fun z w hw => QuotientAddGroup.eq_iff_sub_mem.mpr (by
        rw [add_sub_cancel_left]; exact hw))
    exact ⟨hq.surjective.range_eq ▸ hc⟩
  let f : ℂ ⧸ G → Curve W := project h ∘ Function.surjInv hq.surjective
  have hf : f ∘ q = project h := by
    funext z
    exact (project_eq_iff h _ _).mpr (QuotientAddGroup.eq_iff_sub_mem.mp
      (Function.surjInv_eq hq.surjective (q z)).symm)
  have hc : Continuous f := hq.continuous_iff.mpr (hf.symm ▸ continuous_project h)
  have hs : Function.Surjective f := Function.Surjective.of_comp
    (show Function.Surjective (f ∘ q) by rw [hf]; exact project_surjective h)
  have hp : IsQuotientMap (project h) := hf ▸ (hc.isClosedMap.isQuotientMap hc hs).comp hq
  exact (hp.isAddQuotientCoveringMap_of_addSubgroup G
    (isDiscrete_iff_discreteTopology.mpr (inferInstanceAs (DiscreteTopology L.lattice)))
    (fun {z w} => by rw [← sub_eq_add_neg]; exact project_eq_iff h z w)).isCoveringMap

theorem lift_existsUnique (h : Normalized W L) (γ : C(ℝ, Curve W)) (z : ℂ)
    (hz : project h z = γ 0) : ∃! u : C(ℝ, ℂ), u 0 = z ∧ project h ∘ u = γ :=
  (covering h).existsUnique_continuousMap_lifts γ 0 z hz

def line (z d : ℂ) : C(ℝ, ℂ) := ⟨fun t => z + t * d, by fun_prop⟩

def tracePath (h : Normalized W L) (u : C(ℝ, ℂ)) : C(ℝ, Curve W) :=
  ⟨project h ∘ u, (continuous_project h).comp u.continuous⟩

theorem line_displacement (z d : ℂ) : line z d 1 - line z d 0 = d := by
  simp [line]

theorem closed_iff (h : Normalized W L) {γ : C(ℝ, Curve W)} {u : C(ℝ, ℂ)}
    (hu : project h ∘ u = γ) : γ 0 = γ 1 ↔ u 1 - u 0 ∈ L.lattice := by
  rw [← hu]
  exact project_eq_iff h _ _

/-- Endpoint 1, for loops at any prescribed base point. -/
theorem loop_displacements (h : Normalized W L) (z : ℂ) :
    {d | ∃ γ : C(ℝ, Curve W), γ 0 = γ 1 ∧
      ∃ u : C(ℝ, ℂ), u 0 = z ∧ project h ∘ u = γ ∧ u 1 - u 0 = d} =
      (L.lattice : Set ℂ) := by
  ext d
  constructor
  · rintro ⟨γ, hc, u, _, hu, rfl⟩
    exact (closed_iff h hu).mp hc
  · intro hd
    refine ⟨tracePath h (line z d), (closed_iff h (u := line z d) rfl).mpr ?_,
      line z d, by simp [line], rfl, line_displacement z d⟩
    rwa [line_displacement]

end CmPeriodsRidout.CurveBridge
