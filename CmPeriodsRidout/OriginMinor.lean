import CmPeriodsRidout.OriginExpansion
import CmPeriodsRidout.OriginEntry
import CmPeriodsRidout.Labels
import QuadraticPi.EllipticOriginQuarticLogDeterminant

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

def clearedMinor (A B a : ℤ) (d : ℕ) {G : BaseData} {w : Fin G.m → ℚ} {H : ℕ}
    (S : ℕ) (T : Fin G.m → ℕ) (gridMultiplier : Fin G.K → Order d)
    (p : Fin G.m → ℤ) (q : Fin G.m → ℕ) (sel : Row G w H → Column G w H) :
    Matrix (Row G w H) (Row G w H) (Order d) :=
  fun r c => originClearedEntry A B a d S T (gridMultiplier r.1) p q (taylor r)
    (poleX (sel c)) (poleT (sel c)) (beta r) (alpha (sel c))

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

private def additiveTag {G : BaseData} {w : Fin G.m → ℚ}
    (hw : ∀ i, 0 < w i) {H : ℕ} (c : Column G w H) (τ : ∀ i, Fin (alpha c i + 1)) :
    ↥(realWeightedSimplex (weights w) (H : ℝ)) :=
  ⟨fun i => τ i, (mem_realWeightedSimplex (fun i => by exact_mod_cast hw i)).mpr
    (le_trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.le_of_lt_succ (τ i).isLt) (by exact_mod_cast (hw i).le))
      (EllipticOriginQuarticMinorLower.source_additive_bound G w hw H c))⟩

/-- Extend the sum over componentwise bounded tags to the finite label space. -/
private theorem sum_label_extension {I J R : Type*} [Fintype I] [Fintype J] [AddCommMonoid R]
    (f : I → J) (hf : Function.Injective f) (v : J → R)
    (hz : ∀ j, j ∉ Set.range f → v j = 0) :
    (∑ i, v (f i)) = ∑ j, v j := by
  classical
  rw [← Finset.sum_image (fun _ _ _ _ h => hf h)]
  exact Finset.sum_subset (Finset.subset_univ _) (fun j _ hj =>
    hz j (fun ⟨i, hi⟩ => hj (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)))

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
  classical
  let J := Label G.K (G.w0 : ℝ) (weights w) H
  let z (j : Fin G.K) := originCenter T (gridMultiplier j) p
  let g (i : Fin G.m) := Polynomial.C (u i : Order d) * originLog A B a d (T i)
  let C (r : Row G w H) (t : J) : Order d :=
    if t.1 = r.1 then
      logCoeff (originBase A B a d S t.2.1 t.2.2.1) g (taylor r) (beta r) t.2.2.2.val
    else 0
  let V (t : J) (c : Row G w H) : Order d :=
    if (t.2.1 : ℕ) = poleX (sel c) ∧ (t.2.2.1 : ℕ) = poleT (sel c) ∧
        (∀ i, t.2.2.2.val i ≤ alpha (sel c) i) then
      centerCoeff (z t.1) t.2.2.2.val (alpha (sel c))
    else 0
  have hM : clearedMinor A B a d S T gridMultiplier p q sel =
      fun r => ∑ t : J, ((base : Order d) ^ exponent n (beta r) t.2.2.2.val * C r t) • V t := by
    ext r c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, clearedMinor, originClearedEntry]
    have hg (i : Fin G.m) : Polynomial.C (q i : Order d) * originLog A B a d (T i) =
        Polynomial.C ((base : Order d) ^ n i) * g i := by
      rw [hq i, Nat.cast_mul, Nat.cast_pow, map_mul, mul_assoc]
    simp_rw [hg, clearedEntry_denominator]
    let f (τ : ∀ i, Fin (alpha (sel c) i + 1)) : J :=
      (r.1, ⟨poleX (sel c), Nat.lt_succ_of_le (Nat.le_floor (source_pole_bound hw (sel c)))⟩,
        ⟨poleT (sel c), Nat.lt_succ_of_le (Finset.mem_filter.mp (sel c).property).2⟩,
        additiveTag hw (sel c) τ)
    have hf : Function.Injective f := by
      intro τ σ h
      funext i
      exact Fin.ext (congrArg (fun t : J => t.2.2.2.val i) h)
    have hz (t : J) (ht : t ∉ Set.range f) :
        ((base : Order d) ^ exponent n (beta r) t.2.2.2.val * C r t) * V t c = 0 := by
      by_cases hj : t.1 = r.1
      · by_cases hs : (t.2.1 : ℕ) = poleX (sel c) ∧ (t.2.2.1 : ℕ) = poleT (sel c) ∧
            (∀ i, t.2.2.2.val i ≤ alpha (sel c) i)
        · exfalso
          apply ht
          refine ⟨fun i => ⟨t.2.2.2.val i, Nat.lt_succ_of_le (hs.2.2 i)⟩, ?_⟩
          exact Prod.ext hj.symm (Prod.ext (Fin.ext hs.1.symm)
            (Prod.ext (Fin.ext hs.2.1.symm) (Subtype.ext rfl)))
        · simp [V, hs]
      · simp [C, hj]
    rw [← sum_label_extension f hf _ hz]
    apply Finset.sum_congr rfl
    intro τ _
    have hτ (i : Fin G.m) : (τ i : ℕ) ≤ alpha (sel c) i := Nat.le_of_lt_succ (τ i).isLt
    simp [C, V, f, additiveTag, z, hτ]
  rw [hM]
  apply supported_power_dvd_det _ _ _ C V
  intro f hf hs
  apply hL f hf
  intro r i
  by_contra! h
  apply hs r
  by_cases hj : (f r).1 = r.1
  · simp only [C, if_pos hj]
    apply logCoeff_eq_zero
    exact fun hle => (not_le_of_gt h) (hle i)
  · simp [C, hj]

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
  classical
  let J := NumeratorLabel (G.v0 : ℝ) (weights w) H
  let z (j : Fin G.K) := originCenter T (gridMultiplier j) u
  let g (i : Fin G.m) := Polynomial.C (q i : Order d) * originLog A B a d (T i)
  let C (r : Row G w H) (t : J) : Order d :=
    if (t.1 : ℕ) = taylor r then centerCoeff (z r.1) (beta r) t.2.val else 0
  let V (t : J) (c : Row G w H) : Order d :=
    if ∀ i, t.2.val i ≤ alpha (sel c) i then
      logCoeff (originBase A B a d S (poleX (sel c)) (poleT (sel c))) g
        t.1 t.2.val (alpha (sel c))
    else 0
  have hM : clearedMinor A B a d S T gridMultiplier p q sel =
      fun r => ∑ t : J, ((base : Order d) ^ exponent n (beta r) t.2.val * C r t) • V t := by
    ext r c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, clearedMinor, originClearedEntry]
    have hz (i : Fin G.m) : originCenter T (gridMultiplier r.1) p i = (base : Order d) ^ n i * z r.1 i := by
      rw [originCenter, hp i, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      dsimp [z, originCenter]
      ring
    simp_rw [hz, clearedEntry_numerator]
    let f (τ : ∀ i, Fin (alpha (sel c) i + 1)) : J :=
      (⟨taylor r, Nat.lt_succ_of_le (Nat.le_floor (row_taylor_bound hw r))⟩,
        additiveTag hw (sel c) τ)
    have hf : Function.Injective f := by
      intro τ σ h
      funext i
      exact Fin.ext (congrArg (fun t : J => t.2.val i) h)
    have hzero (t : J) (ht : t ∉ Set.range f) :
        ((base : Order d) ^ exponent n (beta r) t.2.val * C r t) * V t c = 0 := by
      by_cases hs : (t.1 : ℕ) = taylor r
      · by_cases ht' : ∀ i, t.2.val i ≤ alpha (sel c) i
        · exfalso
          exact ht ⟨fun i => ⟨t.2.val i, Nat.lt_succ_of_le (ht' i)⟩,
            Prod.ext (Fin.ext hs.symm) (Subtype.ext rfl)⟩
        · simp [V, ht']
      · simp [C, hs]
    rw [← sum_label_extension f hf _ hzero]
    apply Finset.sum_congr rfl
    intro τ _
    have hτ (i : Fin G.m) : (τ i : ℕ) ≤ alpha (sel c) i := Nat.le_of_lt_succ (τ i).isLt
    simp [C, V, f, additiveTag, z, hτ]
  rw [hM]
  apply supported_power_dvd_det _ _ _ C V
  intro f hf hs
  apply hL f hf
  intro r i
  by_contra! h
  apply hs r
  by_cases hj : ((f r).1 : ℕ) = taylor r
  · simp only [C, if_pos hj]
    apply centerCoeff_eq_zero
    exact fun hle => (not_le_of_gt h) (hle i)
  · simp [C, hj]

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
        ((∑ r, alpha (sel r) i) - ∑ r, beta r i)) *
      (selectedMinor A B a G w H S T
        (fun j i => LemniscateArithmetic.center (orderCast d (gridMultiplier j)) (p i) (q i)) sel).det := by
  classical
  let R := Row G w H
  let D (i : Fin G.m) : ℂ := ((q i * logLCM T i : ℕ) : ℂ)
  let M := EllipticOriginQuarticDeterminantArithmetic.matrix A B a S T (fun r : R => orderCast d (gridMultiplier r.1)) p q taylor
    (fun r => poleX (sel r)) (fun r => poleT (sel r)) beta (fun r => alpha (sel r))
  have hm := selectedMinor_eq_arithmetic A B a G w H S T (fun j => orderCast d (gridMultiplier j)) p q sel
  rw [hm] at hdet ⊢
  have hD (i : Fin G.m) : D i ≠ 0 := by
    dsimp only [D]
    exact_mod_cast mul_ne_zero (hq i) (Nat.lcmUpto_ne_zero _)
  rw [RingHom.map_det]
  have hM : (clearedMinor A B a d S T gridMultiplier p q sel).map (orderCast d) =
      fun r c => (∏ i, D i ^ beta r i)⁻¹ * ((∏ i, D i ^ alpha (sel c) i) * M r c) := by
    ext r c
    rw [Matrix.map_apply, clearedMinor, map_originClearedEntry _ _ _ _ _ _ _ _ _ hq]
    change (∏ i, D i ^ (alpha (sel c) i - beta r i)) * M r c = _
    by_cases h : ∀ i, beta r i ≤ alpha (sel c) i
    · have hp : (∏ i, D i ^ (alpha (sel c) i - beta r i)) =
          (∏ i, D i ^ alpha (sel c) i) / (∏ i, D i ^ beta r i) := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl (fun i _ => (pow_sub₀ _ (hD i) (h i)).symm)
      rw [hp]
      ring
    · have hz : M r c = 0 := EllipticOriginQuarticArithmetic.entry_eq_zero_of_not_le A B a S T
        (orderCast d (gridMultiplier r.1)) p q (taylor r) (poleX (sel c)) (poleT (sel c))
        (beta r) (alpha (sel c)) h
      simp only [hz, mul_zero]
  rw [hM, det_row_column_scale, Finset.prod_inv_distrib, ← div_eq_inv_mul]
  congr 1
  rw [Finset.prod_comm (f := fun r i => D i ^ beta r i),
    Finset.prod_comm (f := fun r i => D i ^ alpha (sel r) i), ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Finset.prod_pow_eq_pow_sum]
  exact (pow_sub₀ _ (hD i) (sum_beta_le_sum_alpha A B a S T
    (fun r : R => orderCast d (gridMultiplier r.1)) p q taylor
    (fun r => poleX (sel r)) (fun r => poleT (sel r)) beta (fun r => alpha (sel r)) hdet i)).symm

end CmPeriodsRidout
