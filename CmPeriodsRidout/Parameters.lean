-- Adapted from the Apache-2.0 lemniscate-partly-smooth parameter argument.
import CmPeriodsRidout.Labels
import QuadraticPi.LemniscateExponentConditional
import QuadraticPi.LemniscateSquareParameters

noncomputable section

namespace CmPeriodsRidout

open Filter QuadraticPi OAI.PiExponent SeparatedWeightPA
open LemniscateDataConstruction LemniscateSquareParameters LemniscateExponentConditional
open scoped BigOperators Topology

open LemniscateSquareParameters in
private theorem tendsto_dimension_label_ratio (A C : ℝ) (hA : 0 < A) (hC : 0 < C)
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

/-- A single dimension satisfies both cheap-label margins and the scalar margins. -/
theorem exists_scalarData_twoSided (nu cost : ℝ) (hnu : 2 < nu) (hcost : 0 ≤ cost) :
    ∃ d : ScalarData nu cost,
      (((d.B.m : ℝ) + 1) * (d.B.v0 : ℝ) / (d.B.w0 : ℝ) *
        ((d.P.A : ℝ) / (d.B.theta : ℝ)) ^ d.B.m < d.P.eta) ∧
      (((d.B.m : ℝ) + 1) / (d.B.K : ℝ) *
        ((d.P.A : ℝ) / (d.B.theta : ℝ)) ^ d.B.m < d.P.eta) := by
  obtain ⟨P⟩ := exists_parameters nu hnu
  let a := Arithmetic.lcmConstant / (P.theta : ℝ)
  let κ := Real.log 2 / 4
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have ha : 0 ≤ a := div_nonneg Arithmetic.lcmConstant_pos.le P.theta_pos.le
  have hCA : (P.C : ℝ) * P.A < 1 :=
    (mul_lt_mul_of_pos_left P.A_lt_B P.C_pos).trans P.CB_lt_one
  have hevent := (tendsto_squareDimension_error_majorant P.theta P.B P.C a
    (Real.log 2) cost P.B_pos P.C_pos P.CB_lt_one
    P.one_lt_C_theta_div_B).eventually (gt_mem_nhds (LemniscateParameterMargin.budget_pos P))
  have hcol := (tendsto_squareDimension_collision P.A P.B P.eta
    P.one_lt_B_div_A P.eta_pos).eventually (eventually_gt_atTop (3 / κ))
  have hfloor := (tendsto_pow_atTop_atTop_of_one_lt P.one_lt_C).eventually
    (eventually_ge_atTop (4 : ℝ))
  have hlabels := (tendsto_dimension_label_ratio P.A P.C P.A_pos P.C_pos hCA).eventually
    (gt_mem_nhds P.eta_pos)
  have hCθ : 0 < (P.C : ℝ) * P.theta := mul_pos P.C_pos P.theta_pos
  have hACθ : 0 < (P.A : ℝ) / ((P.C : ℝ) * P.theta) :=
    div_pos P.A_pos hCθ
  have hACθ1 : (P.A : ℝ) / ((P.C : ℝ) * P.theta) < 1 :=
    (div_lt_one hCθ).2 (P.A_lt_B.trans P.B_lt_C_theta)
  have hnt : Tendsto (fun m : ℕ => 4 * ((m : ℝ) + 1) *
      ((P.A : ℝ) / ((P.C : ℝ) * P.theta)) ^ m) atTop (𝓝 0) := by
    have hi := (one_lt_inv₀ hACθ).2 hACθ1
    simpa only [inv_pow, div_inv_eq_mul, mul_zero, mul_assoc] using
      (tendsto_nat_add_one_div_pow hi).const_mul (4 : ℝ)
  have hnlabel := hnt.eventually (gt_mem_nhds P.eta_pos)
  obtain ⟨m, hm, he, hc, hl, hnl, hf⟩ : ∃ m : ℕ, 1 ≤ m ∧
      (a * (m : ℝ) + Real.log 2) / squareDimensionV P.theta P.B P.C m +
        cost * (squareDimensionK P.C m : ℝ) / squareDimensionW P.B m <
          LemniscateParameterMargin.budget P ∧
      3 < κ * (P.eta ^ 2 * (squareDimensionK P.C m : ℝ) * (P.theta : ℝ) ^ m /
        (((m : ℝ) + 1) * squareDimensionV P.theta P.B P.C m * (P.A : ℝ) ^ m)) ∧
      4 * ((m : ℝ) + 1) * (squareDimensionK P.C m : ℝ) * (P.A : ℝ) ^ m < P.eta ∧
      4 * ((m : ℝ) + 1) * ((P.A : ℝ) / ((P.C : ℝ) * P.theta)) ^ m < P.eta ∧
      4 ≤ (P.C : ℝ) ^ m := by
    apply Filter.Eventually.exists (f := atTop)
    filter_upwards [hevent, hcol, hfloor, hlabels, hnlabel, eventually_ge_atTop (1 : ℕ)]
      with m he hc hf hl hn hm
    refine ⟨hm, (squareDimension_error_le P.theta P.B P.C a (Real.log 2) cost
      P.theta_pos P.B_pos P.C_pos.le ha hlog.le hcost m hf).trans_lt he, ?_, hl, hn, hf⟩
    rw [squareDimension_collision_identity P.theta P.A P.B P.C P.eta P.theta_pos
      P.A_pos P.B_pos P.one_lt_C.le]
    simpa only [mul_comm] using (div_lt_iff₀ hκ).mp hc
  have hvol := squareDimension_volume_lt_one P.theta P.C P.theta_pos
    P.C_pos.le P.C_theta_lt_one m hm
  have hratio := squareDimension_volume P.theta P.B P.C P.theta_pos
    P.B_pos P.one_lt_C.le m
  let K := squareDimensionK P.C m
  let w0 : ℚ := (P.B ^ m)⁻¹
  let v0 : ℚ := 4 * (K : ℚ) * P.theta ^ m * w0
  have hK : 1 ≤ K := squareDimensionK_one_le P.C P.one_lt_C.le m
  have hw0eq : (w0 : ℝ) = squareDimensionW P.B m := by
    simp [w0, squareDimensionW]
  have hv0eq : (v0 : ℝ) = squareDimensionV P.theta P.B P.C m := by
    simp [v0, squareDimensionV, K, hw0eq]
  have hw0 : 0 < (w0 : ℝ) := by
    rw [hw0eq]
    exact squareDimensionW_pos P.B P.B_pos m
  have hv0 : 0 < (v0 : ℝ) := by
    rw [hv0eq]
    exact squareDimensionV_pos P.theta P.B P.C P.theta_pos P.B_pos P.one_lt_C.le m
  let B : BaseData := {
    m := m, K := K, m_pos := hm, K_pos := hK,
    w0 := w0, v0 := v0, theta := P.theta,
    w0_pos := by exact_mod_cast hw0,
    v0_pos := by exact_mod_cast hv0,
    theta_pos := by exact_mod_cast P.theta_pos,
    theta_lt_one := by exact_mod_cast P.theta_lt_one,
    fiber_volume := by exact_mod_cast hvol,
    total_volume := by
      have hr : (K : ℝ) * ((w0 : ℝ) / v0) * (P.theta : ℝ) ^ m < 1 := by
        rw [hw0eq, hv0eq]
        change (squareDimensionK P.C m : ℝ) *
          (squareDimensionW P.B m / squareDimensionV P.theta P.B P.C m) *
            (P.theta : ℝ) ^ m < 1
        rw [hratio]
        norm_num
      exact_mod_cast hr }
  refine ⟨⟨B, squareSide P.C m, rfl, P, rfl, ?_, ?_⟩, ?_, ?_⟩
  · change ((Arithmetic.lcmConstant / (P.theta : ℝ)) * (m : ℝ) + Real.log 2) /
        (v0 : ℝ) + cost * (K : ℝ) / (w0 : ℝ) < _
    rw [hw0eq, hv0eq]
    exact he
  · change 3 < collisionConstant * (P.eta ^ 2 * (K : ℝ) * (P.theta : ℝ) ^ m /
      (((m : ℝ) + 1) * (v0 : ℝ) * (P.A : ℝ) ^ m))
    rw [hv0eq]
    exact hc

  · change ((m : ℝ) + 1) * (v0 : ℝ) / (w0 : ℝ) *
      ((P.A : ℝ) / (P.theta : ℝ)) ^ m < P.eta
    rw [hv0eq, hw0eq, squareDimensionV, div_pow]
    convert hl using 1
    field_simp [ne_of_gt (squareDimensionW_pos P.B P.B_pos m), P.theta_pos.ne']

  · change ((m : ℝ) + 1) / (K : ℝ) * ((P.A : ℝ) / (P.theta : ℝ)) ^ m < P.eta
    have hK' : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hCp := pow_pos P.C_pos m
    have hk := pow_le_four_squareDimensionK P.C P.C_pos.le m hf
    have hdiv : 1 / (K : ℝ) ≤ 4 / (P.C : ℝ) ^ m := by
      apply (div_le_div_iff₀ hK' hCp).2
      simpa only [one_mul] using hk
    calc
      _ ≤ 4 * ((m : ℝ) + 1) * ((P.A : ℝ) / ((P.C : ℝ) * P.theta)) ^ m := by
        calc
          _ = ((m : ℝ) + 1) * (1 / (K : ℝ)) * ((P.A : ℝ) / (P.theta : ℝ)) ^ m := by ring
          _ ≤ ((m : ℝ) + 1) * (4 / (P.C : ℝ) ^ m) *
                ((P.A : ℝ) / (P.theta : ℝ)) ^ m := by
            gcongr
            exact pow_nonneg (div_nonneg P.A_pos.le P.theta_pos.le) _
          _ = _ := by simp only [div_pow, mul_pow]; ring
      _ < _ := hnl

private theorem eventually_cheap_label_of_card_bound {ν cost : ℝ} (d : ScalarData ν cost)
    (q : Fin d.B.m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (g v : ℝ) (hv : 0 < v) (count : ℝ → ℝ)
    (hmargin : g * (1 / v) /
      ((d.B.K : ℝ) * (d.B.theta : ℝ) ^ d.B.m /
        (((d.B.m : ℝ) + 1) * (d.B.v0 : ℝ) * (d.P.A : ℝ) ^ d.B.m)) < d.P.eta)
    (hcount : ∀ H : ℝ, 0 < H → count H ≤
      g * (H / v + 1) * MatrixCounting.lowIndexCount d.P.A q H) :
    ∀ᶠ H : ℝ in atTop, count H ≤ d.P.eta * rowCount d q H := by
  have hA : 0 < d.P.A := by exact_mod_cast d.P.A_pos
  have hθ : 0 < (d.B.theta : ℝ) := by exact_mod_cast d.B.theta_pos
  let T : ℝ := (d.B.K : ℝ) * (d.B.theta : ℝ) ^ d.B.m /
    (((d.B.m : ℝ) + 1) * (d.B.v0 : ℝ) * (d.P.A : ℝ) ^ d.B.m)
  have hK : 0 < (d.B.K : ℝ) := by exact_mod_cast (show 0 < d.B.K by have := d.B.K_pos; omega)
  have hv0 : 0 < (d.B.v0 : ℝ) := by exact_mod_cast d.B.v0_pos
  have hT : 0 < T := by dsimp [T]; positivity
  have ht : Tendsto (fun H : ℝ => rowCount d q H /
      (H * MatrixCounting.lowIndexCount d.P.A q H)) atTop (𝓝 T) := by
    simpa only [MatrixCounting.rowCount, rowCount, Row, LemniscateDeterminant.Row, d.square, T]
      using MatrixCounting.tendsto_row_lowIndex_ratio d.B.K d.B.v0 d.B.theta d.P.A q
        d.B.v0_pos d.B.theta_pos hA hq
  have hfront : Tendsto (fun H : ℝ => g * (1 / v + 1 / H))
      atTop (𝓝 (g * (1 / v))) := by
    have h := (tendsto_id.const_div_atTop (1 : ℝ)).const_add (1 / v)
    simpa using h.const_mul g
  have hh := (hfront.div ht hT.ne').eventually (gt_mem_nhds hmargin)
  filter_upwards [hh, eventually_gt_atTop (0 : ℝ)] with H hH hHp
  have hN : 1 ≤ d.N := by
    have hh := d.B.K_pos
    rw [d.square] at hh
    exact Nat.one_le_iff_ne_zero.2 (fun hz => by simp [hz] at hh)
  have hrows : 0 < rowCount d q H := by
    unfold rowCount Row LemniscateDeterminant.Row
    exact_mod_cast MatrixArithmetic.actual_row_card_pos (pow_pos (by omega : 0 < d.N) 2)
      hv0 hθ hHp (fun i => MatrixArithmetic.ceil_log_weight_pos (hq i))
  apply (hcount H hHp).trans
  let L := MatrixCounting.lowIndexCount d.P.A q H
  change g * (H / v + 1) * L ≤ _
  have hL : 0 ≤ L := Nat.cast_nonneg _
  by_cases hL0 : L = 0
  · rw [hL0, mul_zero]
    exact mul_nonneg d.P.eta_pos.le hrows.le
  have hLH : 0 < H * L := mul_pos hHp (lt_of_le_of_ne hL (Ne.symm hL0))
  have hratio : 0 < rowCount d q H / (H * L) := div_pos hrows hLH
  change g * (1 / v + 1 / H) /
    (rowCount d q H / (H * L)) < d.P.eta at hH
  have hbound := mul_lt_mul_of_pos_right ((div_lt_iff₀ hratio).mp hH) hLH
  have hcancel : d.P.eta * (rowCount d q H / (H * L)) * (H * L) =
      d.P.eta * rowCount d q H := by rw [mul_assoc, div_mul_cancel₀ _ hLH.ne']
  rw [hcancel] at hbound
  calc
    _ = (g * (1 / v + 1 / H)) * (H * L) := by
      field_simp [hHp.ne', hv.ne']
    _ ≤ _ := hbound.le

theorem eventually_cheap_label_card {ν cost : ℝ} (d : ScalarData ν cost)
    (q : Fin d.B.m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hmargin : ((d.B.m : ℝ) + 1) * (d.B.v0 : ℝ) / (d.B.w0 : ℝ) *
      ((d.P.A : ℝ) / (d.B.theta : ℝ)) ^ d.B.m < d.P.eta) :
    ∀ᶠ H : ℝ in atTop,
      (Fintype.card {t : Label d.B.K (d.B.w0 : ℝ) (MatrixArithmetic.logWeights q) H //
        weight (MatrixArithmetic.logWeights q) t.2.2.2 ≤
          (d.P.A : ℝ) * H} : ℝ) ≤ d.P.eta * rowCount d q H := by
  have hw0 : 0 < (d.B.w0 : ℝ) := by exact_mod_cast d.B.w0_pos
  have hw (i : Fin d.B.m) : 0 < MatrixArithmetic.logWeights q i :=
    MatrixArithmetic.ceil_log_weight_pos (hq i)
  have hK : 0 < (d.B.K : ℝ) := by exact_mod_cast (show 0 < d.B.K from d.B.K_pos)
  have hv0 : 0 < (d.B.v0 : ℝ) := by exact_mod_cast d.B.v0_pos
  have hθ : 0 < (d.B.theta : ℝ) := by exact_mod_cast d.B.theta_pos
  apply eventually_cheap_label_of_card_bound d q hq (2 * (d.B.K : ℝ)) (2 * (d.B.w0 : ℝ)) (by positivity)
  · convert hmargin using 1
    rw [div_pow]
    field_simp [hw0.ne', hK.ne', hv0.ne', hθ.ne', d.P.A_pos.ne']
  · intro H hH
    have h := cheap_label_card (K := d.B.K) (w0 := (d.B.w0 : ℝ)) (A := (d.P.A : ℝ)) (H := H) hw
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    refine h'.trans ?_
    unfold MatrixCounting.lowIndexCount
    gcongr
    exact Nat.floor_le (by positivity)

theorem eventually_cheap_numerator_label_card {ν cost : ℝ} (d : ScalarData ν cost)
    (q : Fin d.B.m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (hmargin : ((d.B.m : ℝ) + 1) / (d.B.K : ℝ) *
      ((d.P.A : ℝ) / (d.B.theta : ℝ)) ^ d.B.m < d.P.eta) :
    ∀ᶠ H : ℝ in atTop,
      (Fintype.card {t : NumeratorLabel (d.B.v0 : ℝ) (MatrixArithmetic.logWeights q) H //
        weight (MatrixArithmetic.logWeights q) t.2 ≤ (d.P.A : ℝ) * H} : ℝ) ≤
      d.P.eta * rowCount d q H := by
  have hv0 : 0 < (d.B.v0 : ℝ) := by exact_mod_cast d.B.v0_pos
  have hw (i : Fin d.B.m) : 0 < MatrixArithmetic.logWeights q i :=
    MatrixArithmetic.ceil_log_weight_pos (hq i)
  have hK : 0 < (d.B.K : ℝ) := by exact_mod_cast (show 0 < d.B.K from d.B.K_pos)
  have hθ : 0 < (d.B.theta : ℝ) := by exact_mod_cast d.B.theta_pos
  apply eventually_cheap_label_of_card_bound d q hq 1 (d.B.v0 : ℝ) hv0
  · convert hmargin using 1
    rw [div_pow]
    field_simp [hK.ne', hv0.ne', hθ.ne', d.P.A_pos.ne']
  · intro H hH
    have h := cheap_numerator_label_card (v0 := (d.B.v0 : ℝ)) (A := (d.P.A : ℝ)) (H := H) hw
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    refine h'.trans ?_
    unfold MatrixCounting.lowIndexCount
    rw [one_mul]
    gcongr
    exact Nat.floor_le (div_nonneg hH.le hv0.le)

end CmPeriodsRidout
