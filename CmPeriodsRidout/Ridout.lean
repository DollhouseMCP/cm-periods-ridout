-- The final two-branch contradiction is adapted from lemniscate-partly-smooth (Apache-2.0).
import CmPeriodsRidout.Parameters
import CmPeriodsRidout.OriginLower
import CmPeriodsRidout.Selection
import CmPeriodsRidout.Bounds
import QuadraticPi.EllipticCMCofinalMinors

noncomputable section
namespace CmPeriodsRidout

open Filter QuadraticPi OAI.PiExponent SeparatedWeightPA
open LemniscateDataConstruction LemniscateExponentConditional LemniscateAnalyticRemainder
open EllipticOriginQuarticCoefficientMatrix EllipticOriginQuarticLogDeterminant
open EllipticOriginQuarticArithmeticBound EllipticCMGridSpecialization FinitePrimes
open scoped BigOperators Topology

private theorem theta_lt_margin {νEff cost : ℝ} (d : ScalarData νEff cost)
    (hνEff : 0 < νEff) : (d.B.theta : ℝ) < (d.P.A : ℝ) * (1 - d.P.eta) := by
  have hg := d.P.gap_pos
  have hθ : (d.B.theta : ℝ) < 1 := by exact_mod_cast d.B.theta_lt_one
  rw [← d.theta_eq] at hg
  apply lt_of_sub_pos
  exact pos_of_mul_pos_left (by linarith only [hg, hθ]) hνEff.le

private theorem minor_bounds_contradiction {ν U x θ μ a c e ρ y : ℝ}
    (hνU : 2 < ν + U) (hU : 0 ≤ U) (hx : θ < x) (hm0 : 0 ≤ μ) (hm : μ ≤ θ)
    (hgap : a + c + e < (ν + U) * (x - θ) - (1 - θ))
    (hcol : 1 + (a + c + e) < ρ)
    (hlower : -1 + μ + U * (x - μ) - a ≤ y)
    (hupper : y ≤ c + e + max (-ρ) (-ν * (x - μ))) : False := by
  rcases le_total (-ρ) (-ν * (x - μ)) with hh | hh
  · rw [max_eq_right hh] at hupper
    have hmean := mul_nonneg (show 0 ≤ ν + U - 1 by linarith) (sub_nonneg.mpr hm)
    have hbranch : (ν + U) * (x - θ) - (1 - θ) ≤
        -1 + μ + U * (x - μ) + ν * (x - μ) := by
      calc
        _ = -1 + μ + U * (x - μ) + ν * (x - μ) - (ν + U - 1) * (θ - μ) := by ring
        _ ≤ _ := sub_le_self _ hmean
    linarith only [hgap, hbranch, hlower, hupper]
  · rw [max_eq_left hh] at hupper
    have hmain : -1 ≤ -1 + μ + U * (x - μ) := by
      have hmul := mul_nonneg hU (sub_nonneg.mpr (hm.trans hx.le))
      linarith only [hm0, hmul]
    linarith only [hupper, hlower, hcol, hmain]

set_option maxHeartbeats 900000 in
/-- A fixed valuation profile with effective exponent above two cannot occur
at unbounded rational heights. The analytic exponent can be zero. -/
theorem no_unbounded_twosided_profile
    (L : PeriodPair) (hL : 0 < (EllipticLatticeTheta.ratio L).im)
    (A B a : ℤ) (hg2 : L.g₂ = -4 * (A : ℂ)) (hg3 : L.g₃ = -4 * (B : ℂ))
    (hsimple : deriv (EllipticLatticeTheta.multiplier L) 0 ≠ 0)
    (hdisc : 4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 ≠ 0) (hchart : (a : ℂ) ^ 3 + A * a + B ≠ 0)
    (d : ℕ) (hd : 0 < d)
    (hgen : EllipticCMAction.PreservesLattice L (Complex.I * (Real.sqrt (d : ℝ) : ℂ)))
    (x : ℝ) (hperiod : (x : ℂ) ∈ L.lattice)
    (Pq Pp : Finset ℕ) (u : ℕ → ℝ) (hdisj : Disjoint Pq Pp)
    (hprime : ∀ b ∈ Pq ∪ Pp, Nat.Prime b) (hu : ∀ b ∈ Pq ∪ Pp, 0 ≤ u b)
    (ν : ℝ) (hν : 0 ≤ ν) (heff : 2 < ν + ((∑ b ∈ Pq, u b) + ∑ b ∈ Pp, u b)) :
    ¬ ∀ Q : ℕ, ∃ (p : ℤ) (q : ℕ), Q ≤ q ∧ p ≠ 0 ∧ |x - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν) ∧
      (∀ b ∈ Pq, u b * Real.log (q : ℝ) ≤ valuationWeight b q) ∧
      (∀ b ∈ Pp, u b * Real.log (q : ℝ) ≤ valuationWeight b p.natAbs) := by
  classical
  intro hbad
  let U := (∑ b ∈ Pq, u b) + ∑ b ∈ Pp, u b
  have hU : 0 ≤ U := add_nonneg
    (Finset.sum_nonneg fun b hb => hu b (Finset.mem_union_left _ hb))
    (Finset.sum_nonneg fun b hb => hu b (Finset.mem_union_right _ hb))
  obtain ⟨A0, C0, U0, hA0, hC0, hU0, upper⟩ :=
    EllipticOriginPaperUpper.same_minor_paper_upper L hL A B a hg2 hg3 hsimple
  let r := EllipticCMAnalyticGrid.radiusCoefficient d x
  let ld := Real.sqrt (1 + (d : ℝ))
  have hr : 1 ≤ r := (by norm_num : (1 : ℝ) ≤ 2).trans
    (EllipticCMAnalyticGrid.radiusCoefficient_two_le d x)
  have hld : 1 ≤ ld := by
    dsimp only [ld]
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
  let C := EllipticOriginUpperBudget.quadraticCost A0 C0 U0 r
  have hC : 0 ≤ C := EllipticOriginUpperBudget.quadraticCost_nonneg hA0 hC0.le hU0
  obtain ⟨s, hden, hnum⟩ := exists_scalarData_twoSided (ν + U) C heff hC
  obtain ⟨thresholds, hminor⟩ :=
    EllipticCMCofinalMinors.cofinal_full_minors A B a hdisc hchart d hd s.B s.N s.square
  let F := 1 / (s.B.theta : ℝ)
  let E := Arithmetic.lcmConstant * F / (s.B.v0 : ℝ)
  let b := ν + Real.log ((4 * ld * r) * (s.B.K : ℝ))
  let c := C * (s.B.K : ℝ) / (2 * (s.B.w0 : ℝ))
  let η := s.P.eta
  let A' := (s.P.A : ℝ) * (1 - η)
  let gap := LemniscateParameterMargin.gap s.P
  let budget := LemniscateParameterMargin.budget s.P
  have hbudget : 0 < budget := LemniscateParameterMargin.budget_pos s.P
  have hsmall : 4 * budget ≤ gap := LemniscateParameterMargin.four_budget_le_gap s.P
  have hbudget' : budget ≤ 1 / 4 := by
    dsimp only [budget, LemniscateParameterMargin.budget]
    linarith [min_le_left (1 : ℝ) gap]
  obtain ⟨X, hX⟩ := exists_gt (max (0 : ℝ) ((U + b) / budget))
  have hX0 : 0 < X := (le_max_left _ _).trans_lt hX
  have hWeight : (U + b) / X < budget := by
    apply (div_lt_iff₀ hX0).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hbudget).mp ((le_max_right _ _).trans_lt hX)
  have hInitial : E + c < budget := by
    have hθ : 0 < (s.B.theta : ℝ) := by exact_mod_cast s.B.theta_pos
    have hv : 0 < (s.B.v0 : ℝ) := by exact_mod_cast s.B.v0_pos
    have hw0 : 0 < (s.B.w0 : ℝ) := by exact_mod_cast s.B.w0_pos
    have hm : (1 : ℝ) ≤ s.B.m := by exact_mod_cast s.B.m_pos
    have h1 : E ≤ ((Arithmetic.lcmConstant / (s.B.theta : ℝ)) * s.B.m + Real.log 2) / s.B.v0 := by
      dsimp [E, F]
      apply div_le_div_of_nonneg_right _ hv.le
      rw [mul_one_div]
      calc
        _ ≤ Arithmetic.lcmConstant / (s.B.theta : ℝ) * s.B.m := le_mul_of_one_le_right
          (div_nonneg Arithmetic.lcmConstant_pos.le hθ.le) hm
        _ ≤ _ := le_add_of_nonneg_right (Real.log_nonneg (by norm_num))
    have h2 : c ≤ C * (s.B.K : ℝ) / s.B.w0 := by
      dsimp [c]
      exact div_le_div_of_nonneg_left (by positivity) hw0 (by linarith)
    exact (add_le_add h1 h2).trans_lt s.initial_margin
  let ac := E + U / X
  let an := c + b / X
  have hcost : ac + an < 2 * budget := by
    dsimp only [ac, an]
    rw [add_div] at hWeight
    linarith
  have hgap : ac + an < (ν + U) * (A' - (s.B.theta : ℝ)) - (1 - (s.B.theta : ℝ)) := by
    rw [s.theta_eq]
    change ac + an < gap
    linarith
  have hcollision : 1 + (ac + an) < collisionLimit s := by
    have hc := s.collision_margin
    change 3 < collisionLimit s at hc
    linarith
  obtain ⟨p, q, hpq, hthreshold, hw⟩ := exists_tuple_above_thresholds s.B.m thresholds X _ hbad
  have hq (i : Fin s.B.m) := (hpq i).1
  have hp (i : Fin s.B.m) := (hpq i).2.1
  let e := remainder s q
  have he := tendsto_remainder s q hq
  have hgapEvent := (tendsto_const_nhds.add he :
    Tendsto (fun H => ac + an + e H) atTop (𝓝 (ac + an + 0))).eventually
    (Iio_mem_nhds (by simpa using hgap))
  have hcolEvent := ((tendsto_collisionRate s q hq).sub
    (tendsto_const_nhds.add he : Tendsto (fun H => 1 + (ac + an) + e H) atTop
      (𝓝 (1 + (ac + an) + 0)))).eventually (Ioi_mem_nhds (show
      0 < collisionLimit s - (1 + (ac + an) + 0) by linarith))
  obtain ⟨H0, hH0⟩ := eventually_atTop.mp
    (hgapEvent.and (hcolEvent.and ((eventually_cheap_label_card s q hq hden).and
      (eventually_cheap_numerator_label_card s q hq hnum))))
  obtain ⟨H, hlarge, hH, sel, _, hdet, _⟩ := hminor p q hp hq hthreshold ⌈H0⌉₊
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  obtain ⟨hgapH, hcolH, hcardq, hcardp⟩ := hH0 H ((Nat.le_ceil H0).trans (by exact_mod_cast hlarge))
  let w := MatrixCounting.rationalLogWeights q
  let S := ⌈(H : ℚ) / s.B.v0⌉₊
  let T := logOrders (MatrixArithmetic.logWeights q) F s.B.v0
  have hS : (H : ℚ) ≤ (S : ℚ) * s.B.v0 := (div_le_iff₀ s.B.v0_pos).mp (Nat.le_ceil _)
  have hT (i : Fin s.B.m) : jetWeights s.B w i.succ ≤ (T i : ℚ) * s.B.v0 := by
    have hθ : 0 < (s.B.theta : ℝ) := by exact_mod_cast s.B.theta_pos
    have hv : 0 < (s.B.v0 : ℝ) := by exact_mod_cast s.B.v0_pos
    have ht := logOrders_weight_bound (MatrixArithmetic.logWeights q)
      (fun j => MatrixArithmetic.ceil_log_weight_pos (hq j)) F s.B.v0 s.B.theta hv hθ le_rfl i
    rw [← MatrixCounting.rationalLogWeights_cast] at ht
    change w i / s.B.theta ≤ _
    exact_mod_cast ht
  have htrunc := det_fullSelectedMinor_eq_truncated A B a s.B w
    (MatrixCounting.rationalLogWeights_pos q hq) H S T hS hT
    (centers d s.B s.N s.square p q) sel
  have hLower := selected_minor_twosided_lower s A B a d
    (fun j => ⟨lambda d s.B s.N s.square j, lambda_mem d s.B s.N s.square j⟩)
    Pq Pp u hdisj hprime hu p q hq (fun b hb i => (hpq i).2.2.2.1 b hb)
    (fun b hb i => (hpq i).2.2.2.2 b hb) X H hX0 hH (fun i => (hw i).le)
    (actual_row_card s q H) (actual_row_mean s q H) hcardq hcardp S sel (by
      have ht := hdet
      rw [htrunc] at ht
      exact ht)
  change _ ≤ Real.log ‖(selectedMinor A B a s.B w H S T
    (centers d s.B s.N s.square p q) sel).det‖ / (rowCount s q H * H) at hLower
  rw [← htrunc] at hLower
  have hUpper := upper s.B w (MatrixCounting.rationalLogWeights_pos q hq) H hH
    (centers d s.B s.N s.square p q) (gamma d x s.B s.N s.square)
    (gamma_mem L d hgen x hperiod s.B s.N s.square) sel s.N
    (grid_side_pos s.B s.N s.square) r ld ν X s.P.A η hr hld hν hX0
    (fun i => by simpa only [w, MatrixCounting.rationalLogWeights_cast] using (hw i).le)
    s.P.A_pos.le s.P.eta_pos.le (grid_radius d x s.B s.N s.square)
    (grid_displacement d x ν hν s.B s.N s.square p q hq (fun i => (hpq i).2.2.1)) hdet
  have hcard : Fintype.card (EllipticOriginQuarticCoefficientMatrix.Row s.B w H) =
      Fintype.card (LemniscateExponentConditional.Row s q H) := by
    have hc := actual_row_card s q H
    change (Fintype.card _ : ℝ) = (Fintype.card _ : ℝ) at hc
    exact_mod_cast hc
  rw [hcard] at hUpper
  simp only [w, MatrixCounting.rationalLogWeights_cast, actual_row_mean] at hUpper
  have hKN : (s.N : ℝ) ^ 2 = (s.B.K : ℝ) := by exact_mod_cast s.square.symm
  rw [hKN] at hUpper
  have hUpper' : Real.log ‖(fullSelectedMinor A B a s.B w H
      (centers d s.B s.N s.square p q) sel).det‖ / (rowCount s q H * H) ≤
      an + e H + max (-collisionRate s q H) (-ν * (A' - mean s q H)) := by
    simpa only [an, c, b, C, e, remainder, A', η, collisionRate, tagCount, collisionConstant,
      MatrixCounting.lowIndexCount, rowCount, neg_mul, neg_div] using hUpper
  obtain ⟨hm0, hm⟩ := mean_bounds s q hq H hHR
  change ac + an + e H < (ν + U) * (A' - (s.B.theta : ℝ)) - (1 - (s.B.theta : ℝ)) at hgapH
  change 0 < collisionRate s q H - (1 + (ac + an) + e H) at hcolH
  exact minor_bounds_contradiction heff hU (theta_lt_margin s (by linarith)) hm0 hm hgapH
    (by linarith only [hcolH]) hLower hUpper'

theorem integral_period_ridout_reduced
    (L : PeriodPair) (hL : 0 < (EllipticLatticeTheta.ratio L).im)
    (A B a : ℤ) (hg2 : L.g₂ = -4 * (A : ℂ)) (hg3 : L.g₃ = -4 * (B : ℂ))
    (hsimple : deriv (EllipticLatticeTheta.multiplier L) 0 ≠ 0)
    (hdisc : 4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2 ≠ 0) (hchart : (a : ℂ) ^ 3 + A * a + B ≠ 0)
    (d : ℕ) (hd : 0 < d)
    (hgen : EllipticCMAction.PreservesLattice L (Complex.I * (Real.sqrt (d : ℝ) : ℂ)))
    (x : ℝ) (hx : x ≠ 0) (hperiod : (x : ℂ) ∈ L.lattice) :
    ReducedRidoutBound x := by
  intro S ε hε
  by_contra h
  push Not at h
  have hbad (Q : ℕ) := h (max Q 2) (le_max_right _ _)
  have hc (Q : ℕ) : ∃ (p : ℤ) (q : ℕ), Q ≤ q ∧ p ≠ 0 ∧ Nat.Coprime p.natAbs q ∧
      |x - (p : ℝ) / q| ≤
        (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by
    obtain ⟨p, q, hq, hp, hcop, he⟩ := hbad Q
    exact ⟨p, q, (le_max_left _ _).trans hq, hp, hcop, he⟩
  obtain ⟨Pq, Pp, u, ν, hdisj, hprime, hu, hν, heff, hb⟩ := profiles_of_unbounded hx S ε hε hc
  exact no_unbounded_twosided_profile L hL A B a hg2 hg3 hsimple hdisc hchart d hd hgen
    x hperiod Pq Pp u hdisj hprime hu ν hν heff hb

end CmPeriodsRidout
