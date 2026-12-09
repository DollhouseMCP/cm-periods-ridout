import CmPeriodsRidout.OriginExpansion
import CmPeriodsRidout.OriginEntry
import CmPeriodsRidout.Labels
import QuadraticPi.EllipticOriginQuarticDeterminantArithmetic

noncomputable section
namespace CmPeriodsRidout

open OAI.PiExponent
open scoped BigOperators

/-- The origin degrees and grid centers of the rows and selected columns. -/
structure OriginMinorIndices (I : Type*) (K m : ℕ) where
  center : I → Fin K
  taylor : I → ℕ
  beta : I → Fin m → ℕ
  poleX : I → ℕ
  poleT : I → ℕ
  alpha : I → Fin m → ℕ

def labelledClearedMinor {I : Type*} {K m : ℕ}
    (A B a : ℤ) (d S : ℕ) (T : Fin m → ℕ) (gridMultiplier : Fin K → Order d)
    (p : Fin m → ℤ) (q : Fin m → ℕ) (idx : OriginMinorIndices I K m) :
    Matrix I I (Order d) :=
  fun r c => originClearedEntry A B a d S T (gridMultiplier (idx.center r)) p q
    (idx.taylor r) (idx.poleX c) (idx.poleT c) (idx.beta r) (idx.alpha c)

private def boundedTag {m : ℕ} {w : Fin m → ℝ} (hw : ∀ i, 0 < w i)
    {H : ℝ} {α : Fin m → ℕ} (hα : weight w α ≤ H) (τ : ∀ i, Fin (α i + 1)) :
    ↥(realWeightedSimplex w H) :=
  ⟨fun i => τ i, (mem_realWeightedSimplex hw).mpr
    ((Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ (τ i).isLt) (hw i).le).trans hα)⟩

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
theorem labelled_denominator_power_dvd {I : Type*} [Fintype I] [DecidableEq I]
    {K m : ℕ} (A B a : ℤ) (d : ℕ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {H w0 : ℝ}
    (S : ℕ) (T : Fin m → ℕ) (gridMultiplier : Fin K → Order d)
    (p : Fin m → ℤ) (q u n : Fin m → ℕ) (base L : ℕ)
    (hq : ∀ i, q i = base ^ n i * u i) (idx : OriginMinorIndices I K m)
    (hpoleX : ∀ c, (idx.poleX c : ℝ) ≤ H / (2 * w0))
    (hpoleT : ∀ c, idx.poleT c ≤ 1) (hα : ∀ c, weight w (idx.alpha c) ≤ H)
    (hL : ∀ f : I → Label K w0 w H,
      Function.Injective f → (∀ r i, idx.beta r i ≤ (f r).2.2.2.val i) →
      L ≤ ∑ r, exponent n (idx.beta r) (f r).2.2.2.val) :
    (base : Order d) ^ L ∣ (labelledClearedMinor A B a d S T gridMultiplier p q idx).det := by
  classical
  let J := Label K w0 w H
  let z (j : Fin K) := originCenter T (gridMultiplier j) p
  let g (i : Fin m) := Polynomial.C (u i : Order d) * originLog A B a d (T i)
  let C (r : I) (t : J) : Order d :=
    if t.1 = (idx.center r) then
      logCoeff (originBase A B a d S t.2.1 t.2.2.1) g (idx.taylor r) (idx.beta r) t.2.2.2.val
    else 0
  let V (t : J) (c : I) : Order d :=
    if (t.2.1 : ℕ) = idx.poleX c ∧ (t.2.2.1 : ℕ) = idx.poleT c ∧
        (∀ i, t.2.2.2.val i ≤ idx.alpha c i) then
      centerCoeff (z t.1) t.2.2.2.val (idx.alpha c)
    else 0
  have hM : labelledClearedMinor A B a d S T gridMultiplier p q idx =
      fun r => ∑ t : J, ((base : Order d) ^ exponent n (idx.beta r) t.2.2.2.val * C r t) • V t := by
    ext r c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, labelledClearedMinor, originClearedEntry]
    have hg (i : Fin m) : Polynomial.C (q i : Order d) * originLog A B a d (T i) =
        Polynomial.C ((base : Order d) ^ n i) * g i := by
      rw [hq i, Nat.cast_mul, Nat.cast_pow, map_mul, mul_assoc]
    simp_rw [hg, clearedEntry_denominator]
    let f (τ : ∀ i, Fin (idx.alpha c i + 1)) : J :=
      ((idx.center r), ⟨idx.poleX c, Nat.lt_succ_of_le (Nat.le_floor (hpoleX c))⟩,
        ⟨idx.poleT c, Nat.lt_succ_of_le (hpoleT c)⟩,
        boundedTag hw (hα c) τ)
    have hf : Function.Injective f := by
      intro τ σ h
      funext i
      exact Fin.ext (congrArg (fun t : J => t.2.2.2.val i) h)
    have hz (t : J) (ht : t ∉ Set.range f) :
        ((base : Order d) ^ exponent n (idx.beta r) t.2.2.2.val * C r t) * V t c = 0 := by
      by_cases hj : t.1 = (idx.center r)
      · by_cases hs : (t.2.1 : ℕ) = idx.poleX c ∧ (t.2.2.1 : ℕ) = idx.poleT c ∧
            (∀ i, t.2.2.2.val i ≤ idx.alpha c i)
        · exfalso
          apply ht
          refine ⟨fun i => ⟨t.2.2.2.val i, Nat.lt_succ_of_le (hs.2.2 i)⟩, ?_⟩
          exact Prod.ext hj.symm (Prod.ext (Fin.ext hs.1.symm)
            (Prod.ext (Fin.ext hs.2.1.symm) (Subtype.ext rfl)))
        · simp [V, hs]
      · simp [C, hj]
    rw [← sum_label_extension f hf _ hz]
    apply congrArg (fun v : Order d => (v : ℂ))
    apply Finset.sum_congr rfl
    intro τ _
    have hτ (i : Fin m) : (τ i : ℕ) ≤ idx.alpha c i := Nat.le_of_lt_succ (τ i).isLt
    simp [C, V, f, boundedTag, z, hτ]
  rw [hM]
  apply supported_power_dvd_det _ _ _ C V
  intro f hf hs
  apply hL f hf
  intro r i
  by_contra! h
  apply hs r
  by_cases hj : (f r).1 = (idx.center r)
  · simp only [C, ite_eq_left hj]
    apply logCoeff_eq_zero
    exact fun hle => (not_le_of_gt h) (hle i)
  · simp [C, hj]

/-- Numerator labels retain the Taylor degree and additive tag. The grid
center belongs to the row factor in this expansion. -/
theorem labelled_numerator_power_dvd {I : Type*} [Fintype I] [DecidableEq I]
    {K m : ℕ} (A B a : ℤ) (d : ℕ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) {H v0 : ℝ}
    (S : ℕ) (T : Fin m → ℕ) (gridMultiplier : Fin K → Order d)
    (p u : Fin m → ℤ) (q n : Fin m → ℕ) (base L : ℕ)
    (hp : ∀ i, p i = (base : ℤ) ^ n i * u i) (idx : OriginMinorIndices I K m)
    (htaylor : ∀ r, (idx.taylor r : ℝ) ≤ H / v0)
    (hα : ∀ c, weight w (idx.alpha c) ≤ H)
    (hL : ∀ f : I → NumeratorLabel v0 w H,
      Function.Injective f → (∀ r i, idx.beta r i ≤ (f r).2.val i) →
      L ≤ ∑ r, exponent n (idx.beta r) (f r).2.val) :
    (base : Order d) ^ L ∣ (labelledClearedMinor A B a d S T gridMultiplier p q idx).det := by
  classical
  let J := NumeratorLabel v0 w H
  let z (j : Fin K) := originCenter T (gridMultiplier j) u
  let g (i : Fin m) := Polynomial.C (q i : Order d) * originLog A B a d (T i)
  let C (r : I) (t : J) : Order d :=
    if (t.1 : ℕ) = idx.taylor r then centerCoeff (z (idx.center r)) (idx.beta r) t.2.val else 0
  let V (t : J) (c : I) : Order d :=
    if ∀ i, t.2.val i ≤ idx.alpha c i then
      logCoeff (originBase A B a d S (idx.poleX c) (idx.poleT c)) g
        t.1 t.2.val (idx.alpha c)
    else 0
  have hM : labelledClearedMinor A B a d S T gridMultiplier p q idx =
      fun r => ∑ t : J, ((base : Order d) ^ exponent n (idx.beta r) t.2.val * C r t) • V t := by
    ext r c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, labelledClearedMinor, originClearedEntry]
    have hz (i : Fin m) : originCenter T (gridMultiplier (idx.center r)) p i = (base : Order d) ^ n i * z (idx.center r) i := by
      rw [originCenter, hp i, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
      dsimp [z, originCenter]
      ring
    simp_rw [hz, clearedEntry_numerator]
    let f (τ : ∀ i, Fin (idx.alpha c i + 1)) : J :=
      (⟨idx.taylor r, Nat.lt_succ_of_le (Nat.le_floor (htaylor r))⟩,
        boundedTag hw (hα c) τ)
    have hf : Function.Injective f := by
      intro τ σ h
      funext i
      exact Fin.ext (congrArg (fun t : J => t.2.val i) h)
    have hzero (t : J) (ht : t ∉ Set.range f) :
        ((base : Order d) ^ exponent n (idx.beta r) t.2.val * C r t) * V t c = 0 := by
      by_cases hs : (t.1 : ℕ) = idx.taylor r
      · by_cases ht' : ∀ i, t.2.val i ≤ idx.alpha c i
        · exfalso
          exact ht ⟨fun i => ⟨t.2.val i, Nat.lt_succ_of_le (ht' i)⟩,
            Prod.ext (Fin.ext hs.symm) (Subtype.ext rfl)⟩
        · simp [V, ht']
      · simp [C, hs]
    rw [← sum_label_extension f hf _ hzero]
    apply congrArg (fun v : Order d => (v : ℂ))
    apply Finset.sum_congr rfl
    intro τ _
    have hτ (i : Fin m) : (τ i : ℕ) ≤ idx.alpha c i := Nat.le_of_lt_succ (τ i).isLt
    simp [C, V, f, boundedTag, z, g, hτ]
  rw [hM]
  apply supported_power_dvd_det _ _ _ C V
  intro f hf hs
  apply hL f hf
  intro r i
  by_contra! h
  apply hs r
  by_cases hj : ((f r).1 : ℕ) = idx.taylor r
  · simp only [C, ite_eq_left hj]
    apply centerCoeff_eq_zero
    exact fun hle => (not_le_of_gt h) (hle i)
  · simp [C, hj]


open QuadraticPi EllipticOriginQuarticDeterminantArithmetic in
/-- Exact determinant identity over the quadratic order, with the total
degree difference for each cleared logarithm. -/
theorem map_labelledClearedMinor_det {I : Type*} [Fintype I] [DecidableEq I]
    (A B a : ℤ) (d : ℕ) {K m : ℕ} (S : ℕ) (T : Fin m → ℕ)
    (gridMultiplier : Fin K → Order d) (p : Fin m → ℤ) (q : Fin m → ℕ)
    (hq : ∀ i, q i ≠ 0) (idx : OriginMinorIndices I K m)
    (hdet : (matrix A B a S T (fun r => orderCast d (gridMultiplier (idx.center r))) p q
      idx.taylor idx.poleX idx.poleT idx.beta idx.alpha).det ≠ 0) :
    orderCast d (labelledClearedMinor A B a d S T gridMultiplier p q idx).det =
      (∏ i, ((q i * logLCM T i : ℕ) : ℂ) ^
        ((∑ r, idx.alpha r i) - ∑ r, idx.beta r i)) *
      (matrix A B a S T (fun r => orderCast d (gridMultiplier (idx.center r))) p q
        idx.taylor idx.poleX idx.poleT idx.beta idx.alpha).det := by
  classical
  let D (i : Fin m) : ℂ := ((q i * logLCM T i : ℕ) : ℂ)
  let M := matrix A B a S T (fun r => orderCast d (gridMultiplier (idx.center r))) p q
    idx.taylor idx.poleX idx.poleT idx.beta idx.alpha
  have hD (i : Fin m) : D i ≠ 0 := by
    dsimp only [D]
    exact_mod_cast mul_ne_zero (hq i) (Nat.lcmUpto_ne_zero _)
  rw [RingHom.map_det]
  have hM : (labelledClearedMinor A B a d S T gridMultiplier p q idx).map (orderCast d) =
      fun r c => (∏ i, D i ^ idx.beta r i)⁻¹ * ((∏ i, D i ^ idx.alpha c i) * M r c) := by
    ext r c
    rw [Matrix.map_apply, labelledClearedMinor, map_originClearedEntry _ _ _ _ _ _ _ _ _ hq]
    change (∏ i, D i ^ (idx.alpha c i - idx.beta r i)) * M r c = _
    by_cases h : ∀ i, idx.beta r i ≤ idx.alpha c i
    · have hp : (∏ i, D i ^ (idx.alpha c i - idx.beta r i)) =
          (∏ i, D i ^ idx.alpha c i) / (∏ i, D i ^ idx.beta r i) := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl (fun i _ => by
          simpa only [div_eq_mul_inv] using (pow_sub₀ _ (hD i) (h i)))
      rw [hp]
      ring
    · have hz : M r c = 0 := EllipticOriginQuarticArithmetic.entry_eq_zero_of_not_le A B a S T
        (orderCast d (gridMultiplier (idx.center r))) p q (idx.taylor r) (idx.poleX c) (idx.poleT c)
        (idx.beta r) (idx.alpha c) h
      simp only [hz, mul_zero]
  change ((labelledClearedMinor A B a d S T gridMultiplier p q idx).map (orderCast d)).det = _
  rw [hM, det_row_column_scale, Finset.prod_inv_distrib, ← div_eq_inv_mul]
  congr 1
  rw [Finset.prod_comm (f := fun r i => D i ^ idx.beta r i),
    Finset.prod_comm (f := fun r i => D i ^ idx.alpha r i), ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [Finset.prod_pow_eq_pow_sum]
  simpa only [div_eq_mul_inv] using (pow_sub₀ _ (hD i) (sum_beta_le_sum_alpha A B a S T
    (fun r => orderCast d (gridMultiplier (idx.center r))) p q idx.taylor
    idx.poleX idx.poleT idx.beta idx.alpha hdet i)).symm

end CmPeriodsRidout
