import QuadraticPi.LemniscateDeterminant
import QuadraticPi.LemniscateSquareParameters

noncomputable section

namespace CmPeriodsRidout

open Filter QuadraticPi OAI.PiExponent
open scoped BigOperators Topology

/-- Grid center, pole degrees, and additive tag of a denominator term. -/
abbrev Label {m : ℕ} (K : ℕ) (w0 : ℝ) (w : Fin m → ℝ) (H : ℝ) :=
  Fin K × Fin (⌊H / (2 * w0)⌋₊ + 1) × Fin 2 × ↥(realWeightedSimplex w H)

def weight {m : ℕ} (w : Fin m → ℝ) (τ : Fin m → ℕ) : ℝ :=
  ∑ i, w i * τ i

/-- The additive numerator degree and Taylor order determine the entire column factor. -/
abbrev NumeratorLabel {m : ℕ} (v0 : ℝ) (w : Fin m → ℝ) (H : ℝ) :=
  Fin (⌊H / v0⌋₊ + 1) × ↥(realWeightedSimplex w H)

theorem cheap_numerator_label_card {m : ℕ} {v0 A H : ℝ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) :
    Fintype.card {t : NumeratorLabel v0 w H // weight w t.2 ≤ A * H} ≤
      (⌊H / v0⌋₊ + 1) * (realWeightedSimplex w (A * H)).card := by
  classical
  let f : {t : NumeratorLabel v0 w H // weight w t.2 ≤ A * H} →
      Fin (⌊H / v0⌋₊ + 1) × ↥(realWeightedSimplex w (A * H)) :=
    fun t => (t.1.1, ⟨t.1.2, (mem_realWeightedSimplex hw).2 t.2⟩)
  have hf : Function.Injective f := by
    intro t s h
    have hfst := congrArg Prod.fst h
    have hsnd := congrArg (fun z => z.2.val) h
    exact Subtype.ext (Prod.ext hfst (Subtype.ext hsnd))
  simpa using Fintype.card_le_of_injective f hf

theorem cheap_label_card {m K : ℕ} {w0 A H : ℝ} {w : Fin m → ℝ}
    (hw : ∀ i, 0 < w i) :
    Fintype.card {t : Label K w0 w H // weight w t.2.2.2 ≤ A * H} ≤
      2 * K * (⌊H / (2 * w0)⌋₊ + 1) * (realWeightedSimplex w (A * H)).card := by
  classical
  let f : {t : Label K w0 w H // weight w t.2.2.2 ≤ A * H} →
      Fin K × Fin (⌊H / (2 * w0)⌋₊ + 1) × Fin 2 × ↥(realWeightedSimplex w (A * H)) :=
    fun t => (t.1.1, t.1.2.1, t.1.2.2.1, ⟨t.1.2.2.2.val, (mem_realWeightedSimplex hw).2 t.2⟩)
  have hf : Function.Injective f := by
    intro t s h
    apply Subtype.ext
    exact Prod.ext (congrArg Prod.fst h) (Prod.ext (congrArg (fun z => z.2.1) h)
      (Prod.ext (congrArg (fun z => z.2.2.1) h) (Subtype.ext (congrArg (fun z => z.2.2.2.val) h))))
  convert Fintype.card_le_of_injective f hf using 1
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  ring

theorem assignment_weight_lower {I J : Type*} [Fintype I] [Fintype J]
    (g : I → J) (hg : Function.Injective g) (W : J → ℝ)
    (hW : ∀ t, 0 ≤ W t) {R η : ℝ} (hR : 0 ≤ R)
    (hcap : (Fintype.card {t : J // W t ≤ R} : ℝ) ≤ η * Fintype.card I) :
    (1 - η) * (Fintype.card I : ℝ) * R ≤ ∑ i, W (g i) := by
  classical
  let cheap := Finset.univ.filter fun i : I => W (g i) ≤ R
  have hc : cheap.card ≤ Fintype.card {t : J // W t ≤ R} := by
    let f : ↥cheap → {t : J // W t ≤ R} :=
      fun i => ⟨g i, (Finset.mem_filter.mp i.property).2⟩
    have hf : Function.Injective f := fun i j h =>
      Subtype.ext (hg (congrArg Subtype.val h))
    simpa using Fintype.card_le_of_injective f hf
  have hcR : (cheap.card : ℝ) ≤ η * Fintype.card I :=
    (by exact_mod_cast hc : (cheap.card : ℝ) ≤ Fintype.card {t : J // W t ≤ R}).trans hcap
  have hs : (∑ i : I, (if W (g i) ≤ R then 0 else R)) ≤ ∑ i, W (g i) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · exact hW _
    · exact le_of_lt (lt_of_not_ge hi)
  have he : (∑ i : I, (if W (g i) ≤ R then 0 else R)) =
      ((Fintype.card I : ℝ) - cheap.card) * R := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hc' : (Finset.univ.filter (fun i : I => ¬ W (g i) ≤ R)).card + cheap.card =
        Fintype.card I := by
      simpa [cheap, add_comm] using
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
          (p := fun i : I => W (g i) ≤ R))
    have hc'' : ((Finset.univ.filter (fun i : I => ¬ W (g i) ≤ R)).card : ℝ) +
        cheap.card = Fintype.card I := by exact_mod_cast hc'
    exact congrArg (fun y : ℝ => y * R) (by linarith only [hc''])
  rw [he] at hs
  exact (show (1 - η) * (Fintype.card I : ℝ) * R ≤ _ by
    apply mul_le_mul_of_nonneg_right _ hR
    linarith only [hcR]).trans hs

open LemniscateSquareParameters in
theorem tendsto_dimension_label_ratio (A C : ℝ) (hA : 0 < A) (hC : 0 < C)
    (hCA : C * A < 1) :
    Tendsto (fun m : ℕ => 4 * ((m : ℝ) + 1) * (squareDimensionK C m : ℝ) * A ^ m)
      atTop (𝓝 0) := by
  have hr : 1 < (C * A)⁻¹ := (one_lt_inv₀ (mul_pos hC hA)).2 hCA
  have ht : Tendsto (fun m : ℕ => 4 * (((m : ℝ) + 1) / ((C * A)⁻¹) ^ m))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_nat_add_one_div_pow hr).const_mul (4 : ℝ)
  apply squeeze_zero (fun m => by positivity) _ ht
  intro m
  rw [inv_pow, div_inv_eq_mul, mul_pow]
  calc
    _ ≤ 4 * ((m : ℝ) + 1) * C ^ m * A ^ m := by
      gcongr
      exact squareDimensionK_le C hC.le m
    _ = _ := by ring

end CmPeriodsRidout
