import CmPeriodsRidout.InvariantDifferential
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import QuadraticPi.EllipticCMAction

/-!
# First check: the rectangle of ratio i√2

We keep the positive scale s arbitrary. This is the full rectangular lattice,
not a rectangular subgrid of a larger lattice. Its cubic is defined by the
actual Eisenstein sums. In particular no numerical choice of scale is needed.
-/

noncomputable section
namespace CmPeriodsRidout.CurveBridge

open Complex QuadraticPi EllipticCMAction
open scoped ComplexConjugate

def model (L : PeriodPair) : WeierstrassCurve ℂ := ⟨0, 0, 0, -L.g₂ / 4, -L.g₃ / 4⟩

theorem model_normalized (L : PeriodPair) : Normalized (model L) L := by
  constructor <;> simp [shortA, shortB, shift, model] <;> ring

theorem cubic_regular (L : PeriodPair) (x : ℂ)
    (hx : x ^ 3 + (model L).a₄ * x + (model L).a₆ = 0) :
    3 * x ^ 2 + (model L).a₄ ≠ 0 := by
  obtain ⟨z, hz, rfl⟩ := wp_onto L x
  have hy : L.derivWeierstrassP z = 0 := by
    apply sq_eq_zero_iff.mp
    unfold model at hx
    dsimp at hx
    linear_combination L.derivWeierstrassP_sq z hz + 4 * hx
  simpa [model, sub_eq_add_neg, neg_div] using wp_regular L hz hy

theorem model_elliptic (L : PeriodPair) : (model L).IsElliptic := by
  have : (model L).IsShortNF := ⟨rfl, rfl, rfl⟩
  refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
  rw [WeierstrassCurve.Δ_of_isShortNF]
  apply mul_ne_zero (by norm_num)
  let A := (model L).a₄
  let B := (model L).a₆
  change 4 * A ^ 3 + 27 * B ^ 2 ≠ 0
  intro he
  by_cases hA : A = 0
  · have hB : B = 0 := by
      rw [hA] at he
      apply sq_eq_zero_iff.mp
      linear_combination he / 27
    exact cubic_regular L 0 (by change (0 : ℂ) ^ 3 + A * 0 + B = 0; simp [hB])
      (by change 3 * (0 : ℂ) ^ 2 + A = 0; simp [hA])
  let x := -3 * B / (2 * A)
  have hd : 3 * x ^ 2 + A = 0 := by
    unfold x
    field_simp
    linear_combination he
  have hx : 2 * A * x + 3 * B = 0 := by unfold x; field_simp; ring
  apply cubic_regular L x _ hd
  change x ^ 3 + A * x + B = 0
  linear_combination x / 3 * hd + hx / 3

namespace Rectangle

def tau : ℂ := I * (Real.sqrt 2 : ℂ)

theorem tau_sq : tau ^ 2 = -2 := by
  rw [tau, mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem tau_im : 0 < tau.im := by simp [tau]

variable {s : ℝ} (hs : 0 < s)

def pair : PeriodPair where
  ω₁ := s
  ω₂ := tau * s
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro a b h
    have hb : b * (tau.im * s) = 0 := by simpa using congrArg Complex.im h
    have hb' := (mul_eq_zero.mp hb).resolve_right (mul_pos tau_im hs).ne'
    have ha : a * s = 0 := by simpa [hb'] using congrArg Complex.re h
    exact ⟨(mul_eq_zero.mp ha).resolve_right hs.ne', hb'⟩

theorem cm : PreservesLattice (pair hs) tau := by
  intro z hz
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
  refine PeriodPair.mem_lattice.mpr ⟨-2 * n, m, ?_⟩
  simp only [pair, Int.cast_mul, Int.cast_neg, Int.cast_ofNat]
  linear_combination -(n : ℂ) * s * tau_sq

theorem stable (z : ℂ) (hz : z ∈ (pair hs).lattice) : conj z ∈ (pair hs).lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
  refine PeriodPair.mem_lattice.mpr ⟨m, -n, ?_⟩
  simp [pair, tau]

def conjugation : (pair hs).lattice ≃ (pair hs).lattice where
  toFun z := ⟨conj z.val, stable hs _ z.property⟩
  invFun z := ⟨conj z.val, stable hs _ z.property⟩
  left_inv _ := Subtype.ext (conj_conj _)
  right_inv _ := Subtype.ext (conj_conj _)

theorem real_G (k : ℕ) : conj ((pair hs).G k) = (pair hs).G k := by
  rw [PeriodPair.G, Complex.conj_tsum]
  conv_rhs => rw [← (conjugation hs).tsum_eq]
  apply tsum_congr
  intro z
  simp [conjugation]

theorem real_model : conj (model (pair hs)).a₄ = (model (pair hs)).a₄ ∧
    conj (model (pair hs)).a₆ = (model (pair hs)).a₆ := by
  simp [model, PeriodPair.g₂, PeriodPair.g₃, real_G hs, map_ofNat]

/-- Endpoint 1 on the rectangular CM model. -/
theorem loop_lifts (z : ℂ) :
    {d | ∃ γ : C(ℝ, Curve (model (pair hs))), γ 0 = γ 1 ∧
      ∃ u : C(ℝ, ℂ), u 0 = z ∧ project (model_normalized (pair hs)) ∘ u = γ ∧ u 1 - u 0 = d} =
      ((pair hs).lattice : Set ℂ) := loop_displacements (model_normalized _) z

/-- Endpoint 2 on the same model, with the canonical differential. -/
theorem pullback (z v : ℂ) :
    let π := project (model_normalized (pair hs))
    omega (π z) (deriv (localCoord (π z) ∘ π) z * v) = v :=
  pullback_omega (model_normalized _) z v

theorem closed_integral {γ : C(ℝ, Curve (model (pair hs)))}
    (hc : γ 0 = γ 1) (ha : Admissible γ 0 1) :
    (∃ u : C(ℝ, ℂ), project (model_normalized (pair hs)) ∘ u = γ ∧
      integral γ = u 1 - u 0) ∧ integral γ ∈ (pair hs).lattice :=
  closed_cycle (model_normalized _) hc ha

theorem real_periods (r : ℝ) :
    (r : ℂ) ∈ periods (model (pair hs)) ↔ ∃ m : ℤ, r = (m : ℝ) * s := by
  rw [periods_eq_lattice (model_normalized (pair hs))]
  constructor
  · intro hr
    obtain ⟨m, n, he⟩ := PeriodPair.mem_lattice.mp hr
    exact ⟨m, by simpa [pair, tau] using congrArg Complex.re he.symm⟩
  · rintro ⟨m, rfl⟩
    exact PeriodPair.mem_lattice.mpr ⟨m, 0, by simp [pair]⟩


def traversal (d : ℂ) := tracePath (model_normalized (pair hs)) (line 0 d)

/-- The oriented primitive loop starts at O and traverses the real locus once. -/
def once := traversal hs s

theorem once_real (t : ℝ) :
    (once hs t).val.map (fun q => (conj q.1, conj q.2)) = (once hs t).val := by
  let z : ℂ := t * (s : ℂ)
  have hc : conj z = z := by simp [z]
  have hx : conj ((pair hs).weierstrassP z) = (pair hs).weierstrassP z := by
    rw [PeriodPair.weierstrassP, Complex.conj_tsum]
    conv_rhs => rw [← (conjugation hs).tsum_eq]
    apply tsum_congr
    intro w
    simp [conjugation, hc]
  have hy : conj ((pair hs).derivWeierstrassP z) = (pair hs).derivWeierstrassP z := by
    rw [PeriodPair.derivWeierstrassP, map_neg, Complex.conj_tsum]
    congr 1
    conv_rhs => rw [← (conjugation hs).tsum_eq]
    apply tsum_congr
    intro w
    simp [conjugation, hc, map_ofNat]
  have he : once hs t = project (model_normalized (pair hs)) z := by
    change project (model_normalized (pair hs)) (0 + (t : ℂ) * s) = _
    rw [zero_add]
  rw [he]
  by_cases hz : z ∈ (pair hs).lattice
  · rw [project_mem _ hz]; rfl
  rw [project_off _ hz]
  simp [affine, X, Y, model, shift, hx, hy, map_ofNat]

theorem primitive_real_period :
    (once hs) 0 = (once hs) 1 ∧ Admissible (once hs) 0 1 ∧
    integral (once hs) = (s : ℂ) ∧
    IsLeast {r : ℝ | 0 < r ∧ (r : ℂ) ∈ periods (model (pair hs))} s := by
  have ha := line_arc (model_normalized (pair hs)) 0 s
  refine ⟨(closed_iff (model_normalized (pair hs)) (u := line 0 s) rfl).mpr ?_,
    ha.1, ha.2, ⟨hs, (real_periods hs s).mpr ⟨1, by simp⟩⟩, ?_⟩
  · rw [line_displacement]
    exact (pair hs).ω₁_mem_lattice
  · rintro r ⟨hr, hm⟩
    obtain ⟨m, rfl⟩ := (real_periods hs r).mp hm
    have hpos : 0 < (m : ℝ) := pos_of_mul_pos_left hr hs.le
    have hm' : (1 : ℤ) ≤ m := Int.add_one_le_of_lt (by exact_mod_cast hpos)
    exact le_mul_of_one_le_left hs.le (by exact_mod_cast hm')

/-- The two half-intervals of the doubled traversal are the original loop and
its pointwise conjugate. Their combined integral has index two. -/
theorem conjugate_double :
    let δ := traversal hs (2 * s)
    δ 0 = δ 1 ∧ Admissible δ 0 1 ∧
    (∀ t : ℝ, δ (t / 2) = once hs t ∧
      (δ ((t + 1) / 2)).val = (once hs t).val.map (fun q => (conj q.1, conj q.2))) ∧
    integral δ = 2 * integral (once hs) ∧ integral δ ≠ integral (once hs) := by
  have ha := line_arc (model_normalized (pair hs)) 0 (2 * s)
  have ho : integral (once hs) = (s : ℂ) := (primitive_real_period hs).2.2.1
  have hm : (s : ℂ) ∈ (pair hs).lattice := (pair hs).ω₁_mem_lattice
  refine ⟨(closed_iff (model_normalized (pair hs)) (u := line 0 (2 * s)) rfl).mpr ?_,
    ha.1, ?_, ha.2.trans (by rw [ho]), ?_⟩
  · rw [line_displacement, two_mul]
    exact (pair hs).lattice.add_mem hm hm
  · intro t
    rw [once_real]
    constructor
    · change project (model_normalized (pair hs)) (0 + (↑(t / 2) : ℂ) * (2 * s)) = project (model_normalized (pair hs)) (0 + (t : ℂ) * s)
      congr 1
      push_cast
      ring
    · have he : traversal hs (2 * s) ((t + 1) / 2) = once hs t := by
        change project (model_normalized (pair hs)) (0 + (↑((t + 1) / 2) : ℂ) * (2 * s)) = project (model_normalized (pair hs)) (0 + (t : ℂ) * s)
        rw [show 0 + (↑((t + 1) / 2) : ℂ) * (2 * s) = (0 + (t : ℂ) * s) + s by
          push_cast; ring]
        exact project_add _ _ ⟨_, hm⟩
      exact congrArg Subtype.val he
  · rw [traversal, ha.2, ho, two_mul]
    intro he
    apply hs.ne'
    apply Complex.ofReal_eq_zero.mp
    linear_combination he

end Rectangle
end CmPeriodsRidout.CurveBridge
