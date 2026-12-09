import CmPeriodsRidout.LabelledMinor
import QuadraticPi.EllipticOriginQuarticMinorLower

noncomputable section
namespace CmPeriodsRidout

open QuadraticPi OAI.PiExponent SeparatedWeightPA
open EllipticOriginQuarticCoefficientMatrix EllipticOriginQuarticFrame
open scoped BigOperators

abbrev weights {m : ℕ} (w : Fin m → ℚ) (i : Fin m) : ℝ := w i
abbrev beta {G : BaseData} {w : Fin G.m → ℚ} {H : ℕ}
    (r : Row G w H) (i : Fin G.m) : ℕ := r.2.val i.succ
abbrev alpha {G : BaseData} {w : Fin G.m → ℚ} {H : ℕ}
    (c : Column G w H) (i : Fin G.m) : ℕ := c.val i.succ.succ
abbrev poleX {G : BaseData} {w : Fin G.m → ℚ} {H : ℕ}
    (c : Column G w H) : ℕ := c.val 0
abbrev poleT {G : BaseData} {w : Fin G.m → ℚ} {H : ℕ}
    (c : Column G w H) : ℕ := c.val (0 : Fin (G.m + 1)).succ
abbrev taylor {G : BaseData} {w : Fin G.m → ℚ} {H : ℕ}
    (r : Row G w H) : ℕ := r.2.val 0

private def originMinorIndices {G : BaseData} {w : Fin G.m → ℚ} {H : ℕ}
    (sel : Row G w H → Column G w H) : OriginMinorIndices (Row G w H) G.K G.m :=
  ⟨Prod.fst, taylor, beta, fun c => poleX (sel c), fun c => poleT (sel c), fun c => alpha (sel c)⟩

def clearedMinor (A B a : ℤ) (d : ℕ) {G : BaseData} {w : Fin G.m → ℚ} {H : ℕ}
    (S : ℕ) (T : Fin G.m → ℕ) (gridMultiplier : Fin G.K → Order d)
    (p : Fin G.m → ℤ) (q : Fin G.m → ℕ) (sel : Row G w H → Column G w H) :
    Matrix (Row G w H) (Row G w H) (Order d) :=
  labelledClearedMinor A B a d S T gridMultiplier p q (originMinorIndices sel)

private theorem source_pole_bound {G : BaseData} {w : Fin G.m → ℚ}
    (hw : ∀ i, 0 < w i) {H : ℕ} (c : Column G w H) :
    (poleX c : ℝ) ≤ (H : ℝ) / (2 * (G.w0 : ℝ)) := by
  have hh := (WeightedGeometryScale.mem_monomials _
    (EllipticOriginQuarticUpper.ambientWeights_pos G.m G.w0_pos w hw) H c.val).mp
      (Finset.mem_filter.mp c.property).1
  simp only [Fin.sum_univ_succ, EllipticOriginQuarticUpper.ambientWeights,
    Fin.cases_zero, Fin.cases_succ] at hh
  have hw0 := G.w0_pos
  have h1 : 0 ≤ (4 * G.w0) * (poleT c : ℚ) := by positivity
  have hs : 0 ≤ ∑ i, w i * (alpha c i : ℚ) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (Nat.cast_nonneg _))
  have hp : (2 * G.w0) * (poleX c : ℚ) ≤ (H : ℚ) := by linarith
  have hw0R : (0 : ℝ) < G.w0 := by exact_mod_cast G.w0_pos
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (G.w0 : ℝ))).2
  have hp' : (poleX c : ℚ) * (2 * G.w0) ≤ (H : ℚ) := by
    simpa only [mul_comm (poleX c : ℚ)] using hp
  exact_mod_cast hp'

private theorem row_taylor_bound {G : BaseData} {w : Fin G.m → ℚ}
    (hw : ∀ i, 0 < w i) {H : ℕ} (r : Row G w H) :
    (taylor r : ℝ) ≤ (H : ℝ) / (G.v0 : ℝ) := by
  have hv : (0 : ℝ) < G.v0 := by exact_mod_cast G.v0_pos
  have hh := (mem_strictWeightedSimplex
    (fun i => by exact_mod_cast jetWeights_pos G w hw i)).mp r.2.property
  simp only [Fin.sum_univ_succ, jetWeights, Fin.cases_zero, Fin.cases_succ, Rat.cast_div] at hh
  have hs : 0 ≤ ∑ i, ((w i : ℝ) / (G.theta : ℝ)) * (beta r i : ℝ) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (by exact_mod_cast
      (div_pos (hw i) G.theta_pos).le) (Nat.cast_nonneg _))
  apply (le_div_iff₀ hv).2
  linarith

/-- Denominator labels retain the center and both pole degrees. Each supported
injective assignment gives a prime-power factor of the cleared determinant. -/
theorem denominator_power_dvd (A B a : ℤ) (d : ℕ) {G : BaseData}
    {w : Fin G.m → ℚ} (hw : ∀ i, 0 < w i) {H : ℕ}
    (S : ℕ) (T : Fin G.m → ℕ) (gridMultiplier : Fin G.K → Order d)
    (p : Fin G.m → ℤ) (q u n : Fin G.m → ℕ) (base L : ℕ)
    (hq : ∀ i, q i = base ^ n i * u i) (sel : Row G w H → Column G w H)
    (hL : ∀ f : Row G w H → Label G.K (G.w0 : ℝ) (weights w) H,
      Function.Injective f → (∀ r i, beta r i ≤ (f r).2.2.2.val i) →
      L ≤ ∑ r, exponent n (beta r) (f r).2.2.2.val) :
    (base : Order d) ^ L ∣ (clearedMinor A B a d S T gridMultiplier p q sel).det := by
  exact labelled_denominator_power_dvd A B a d (fun i => by exact_mod_cast hw i) S T gridMultiplier
    p q u n base L hq (originMinorIndices sel)
    (fun c => source_pole_bound hw (sel c))
    (fun c => (Finset.mem_filter.mp (sel c).property).2)
    (fun c => EllipticOriginQuarticMinorLower.source_additive_bound G w hw H (sel c)) hL

/-- Numerator labels retain the Taylor degree and additive tag. The grid
center belongs to the row factor in this expansion. -/
theorem numerator_power_dvd (A B a : ℤ) (d : ℕ) {G : BaseData}
    {w : Fin G.m → ℚ} (hw : ∀ i, 0 < w i) {H : ℕ}
    (S : ℕ) (T : Fin G.m → ℕ) (gridMultiplier : Fin G.K → Order d)
    (p u : Fin G.m → ℤ) (q n : Fin G.m → ℕ) (base L : ℕ)
    (hp : ∀ i, p i = (base : ℤ) ^ n i * u i) (sel : Row G w H → Column G w H)
    (hL : ∀ f : Row G w H → NumeratorLabel (G.v0 : ℝ) (weights w) H,
      Function.Injective f → (∀ r i, beta r i ≤ (f r).2.val i) →
      L ≤ ∑ r, exponent n (beta r) (f r).2.val) :
    (base : Order d) ^ L ∣ (clearedMinor A B a d S T gridMultiplier p q sel).det := by
  exact labelled_numerator_power_dvd A B a d (fun i => by exact_mod_cast hw i) S T gridMultiplier
    p u q n base L hp (originMinorIndices sel) (row_taylor_bound hw)
    (fun c => EllipticOriginQuarticMinorLower.source_additive_bound G w hw H (sel c)) hL

open EllipticOriginQuarticDeterminantArithmetic in
/-- The grade-sensitive row and column factors yield exactly the product
of denominator powers indexed by the total degree differences. -/
theorem map_clearedMinor_det (A B a : ℤ) (d : ℕ) {G : BaseData}
    {w : Fin G.m → ℚ} {H : ℕ}
    (S : ℕ) (T : Fin G.m → ℕ) (gridMultiplier : Fin G.K → Order d)
    (p : Fin G.m → ℤ) (q : Fin G.m → ℕ) (hq : ∀ i, q i ≠ 0)
    (sel : Row G w H → Column G w H)
    (hdet : (selectedMinor A B a G w H S T
      (fun j i => LemniscateArithmetic.center (orderCast d (gridMultiplier j)) (p i) (q i)) sel).det ≠ 0) :
    orderCast d (clearedMinor A B a d S T gridMultiplier p q sel).det =
      (∏ i, ((q i * logLCM T i : ℕ) : ℂ) ^
        ((∑ r : Row G w H, alpha (sel r) i) - ∑ r : Row G w H, beta r i)) *
      (selectedMinor A B a G w H S T
        (fun j i => LemniscateArithmetic.center (orderCast d (gridMultiplier j)) (p i) (q i)) sel).det := by
  have hm := selectedMinor_eq_arithmetic A B a G w H S T (fun j => orderCast d (gridMultiplier j)) p q sel
  rw [hm] at hdet ⊢
  exact map_labelledClearedMinor_det A B a d S T gridMultiplier p q hq (originMinorIndices sel) hdet

end CmPeriodsRidout
