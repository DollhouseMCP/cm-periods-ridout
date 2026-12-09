-- The weighted assignment argument is adapted from lemniscate-partly-smooth (Apache-2.0).
import CmPeriodsRidout.OriginMinor
import CmPeriodsRidout.FinitePrimes
import QuadraticPi.LemniscateExponentConditional
import Mathlib.RingTheory.Coprime.Lemmas

noncomputable section
namespace CmPeriodsRidout

open QuadraticPi OAI.PiExponent SeparatedWeightPA
open EllipticOriginQuarticCoefficientMatrix EllipticOriginQuarticFrame
open EllipticOriginQuarticArithmeticBound EllipticOriginQuarticDeterminantArithmetic
open FinitePrimes MatrixArithmetic
open scoped BigOperators

private theorem sum_exponent_lower {m : ℕ} {w : Fin m → ℝ} {H wmin U : ℝ}
    (base : ℕ) (n β τ : Fin m → ℕ) (hβτ : ∀ i, β i ≤ τ i)
    (hmin : 0 < wmin) (hwmin : ∀ i, wmin ≤ w i) (hU : 0 ≤ U)
    (hτ : weight w τ ≤ H) (hn : ∀ i, U * (w i - 1) ≤ (n i : ℝ) * Real.log (base : ℝ)) :
    U * (weight w τ - weight w β) - U * H / wmin ≤
      (exponent n β τ : ℝ) * Real.log (base : ℝ) := by
  have hone : (∑ i, ((τ i - β i : ℕ) : ℝ)) ≤ H / wmin := by
    apply (le_div_iff₀ hmin).2
    rw [mul_comm, Finset.mul_sum]
    apply le_trans _ hτ
    apply Finset.sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le (τ i) (β i)) hmin.le).trans
      (mul_le_mul_of_nonneg_right (hwmin i) (Nat.cast_nonneg _))
  calc
    _ ≤ U * (weight w τ - weight w β) - U * ∑ i, ((τ i - β i : ℕ) : ℝ) := by
      rw [mul_div_assoc]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left hone hU) _
    _ = ∑ i, U * (w i - 1) * ((τ i - β i : ℕ) : ℝ) := by
      simp only [weight, ← Finset.sum_sub_distrib, Finset.mul_sum, Nat.cast_sub (hβτ _)]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, (n i : ℝ) * Real.log (base : ℝ) * ((τ i - β i : ℕ) : ℝ) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hn i) (Nat.cast_nonneg _)
    _ = _ := by
      simp only [exponent, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

private theorem weighted_assignment_exponent {G : BaseData} {w : Fin G.m → ℚ} {H : ℕ}
    (hw : ∀ i, 0 < w i) (hH : 0 < H)
    {wmin A η : ℝ} (hmin : 0 < wmin) (hwmin : ∀ i, wmin ≤ (w i : ℝ)) (hA : 0 ≤ A)
    {J : Type} [Fintype J] (τ : J → Fin G.m → ℕ)
    (hτ : ∀ t, weight (weights w) (τ t) ≤ H)
    (hcard : (Fintype.card {t : J // weight (weights w) (τ t) ≤ A * H} : ℝ) ≤
      η * Fintype.card (Row G w H))
    (base : ℕ) (hb : Nat.Prime base) (u : ℝ) (hu : 0 ≤ u) (n : Fin G.m → ℕ)
    (hn : ∀ i, u * ((w i : ℝ) - 1) ≤ (n i : ℝ) * Real.log (base : ℝ))
    (f : Row G w H → J) (hf : Function.Injective f)
    (hsup : ∀ r i, beta r i ≤ τ (f r) i) :
    ⌈(Fintype.card (Row G w H) : ℝ) * H *
      (u * (A * (1 - η) - rowMean (weights w) H (beta : Row G w H → _)) - u / wmin) /
        Real.log (base : ℝ)⌉₊ ≤
      ∑ r, exponent n (beta r) (τ (f r)) := by
  let := EllipticOriginQuarticMinorLower.row_nonempty G w hw H hH
  let M : ℝ := Fintype.card (Row G w H)
  let μ := rowMean (weights w) H (beta : Row G w H → _)
  have hM : 0 < M := by
    change 0 < (Fintype.card (Row G w H) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Row G w H))
  have hMH : 0 < M * H := mul_pos hM (by exact_mod_cast hH)
  have hlog : 0 < Real.log (base : ℝ) := Real.log_pos (by exact_mod_cast hb.one_lt)
  have hsum := assignment_weight_lower f hf (fun t => weight (weights w) (τ t))
    (fun _ => Finset.sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast (hw i).le) (Nat.cast_nonneg _))
    (mul_nonneg hA (Nat.cast_nonneg _)) hcard
  have hWb : (∑ r : Row G w H, weight (weights w) (beta r)) = M * H * μ := by
    dsimp only [μ, rowMean, weight, M]
    rw [mul_div_cancel₀ _ hMH.ne']
  have hrow (r : Row G w H) := sum_exponent_lower base n (beta r) (τ (f r)) (hsup r)
    hmin hwmin hu (hτ _) hn
  have hh := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hrow r)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hWb] at hh
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ hlog).2
  push_cast
  change u * ((∑ r : Row G w H, weight (weights w) (τ (f r))) - M * H * μ) -
    M * (u * H / wmin) ≤ _ at hh
  calc
    _ = u * ((1 - η) * M * (A * H) - M * H * μ) - M * (u * H / wmin) := by ring
    _ ≤ _ := (sub_le_sub_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hsum _) hu) _).trans hh

private theorem rational_prime_power_product_dvd {d : ℕ} (P : Finset ℕ) (L : ℕ → ℕ) (z : Order d)
    (hP : ∀ b ∈ P, Nat.Prime b) (hd : ∀ b ∈ P, (b : Order d) ^ L b ∣ z) :
    (∏ b ∈ P, (b : Order d) ^ L b) ∣ z := by
  apply Finset.prod_dvd_of_coprime _ hd
  intro a ha b hb hab
  have h : Nat.Coprime a b := (Nat.coprime_primes (hP a ha) (hP b hb)).2 hab
  have hz := (h.isCoprime.map (Int.castRingHom (Order d))).pow (m := L a) (n := L b)
  simpa only [map_natCast, Int.cast_natCast] using hz

open LemniscateDataConstruction LemniscateExponentConditional in
set_option maxHeartbeats 800000 in
theorem selected_minor_twosided_lower {ν cost : ℝ} (s : ScalarData ν cost)
    (A B a : ℤ) (d : ℕ) (gridMultiplier : Fin s.B.K → Order d)
    (Pq Pp : Finset ℕ) (u : ℕ → ℝ) (hdisj : Disjoint Pq Pp)
    (hprime : ∀ b ∈ Pq ∪ Pp, Nat.Prime b) (hu : ∀ b ∈ Pq ∪ Pp, 0 ≤ u b)
    (p : Fin s.B.m → ℤ) (q : Fin s.B.m → ℕ) (hq : ∀ i, 2 ≤ q i)
    (haq : ∀ b ∈ Pq, ∀ i, u b * Real.log (q i : ℝ) ≤ valuationWeight b (q i))
    (hap : ∀ b ∈ Pp, ∀ i, u b * Real.log (q i : ℝ) ≤ valuationWeight b (p i).natAbs)
    (wmin : ℝ) (H : ℕ) (hmin : 0 < wmin) (hH : 0 < H) (hwmin : ∀ i, wmin ≤ logWeights q i)
    (hrowCount : (Fintype.card (EllipticOriginQuarticCoefficientMatrix.Row s.B
      (MatrixCounting.rationalLogWeights q) H) : ℝ) = rowCount s q H)
    (hrowMean : rowMean (logWeights q) H
      (beta : EllipticOriginQuarticCoefficientMatrix.Row s.B (MatrixCounting.rationalLogWeights q) H → _) =
      mean s q H)
    (hcardq : (Fintype.card {t : Label s.B.K (s.B.w0 : ℝ) (logWeights q) H //
      weight (logWeights q) t.2.2.2.val ≤ (s.P.A : ℝ) * H} : ℝ) ≤
        s.P.eta * rowCount s q H)
    (hcardp : (Fintype.card {t : NumeratorLabel (s.B.v0 : ℝ) (logWeights q) H //
      weight (logWeights q) t.2.val ≤ (s.P.A : ℝ) * H} : ℝ) ≤ s.P.eta * rowCount s q H)
    (S : ℕ) (sel : EllipticOriginQuarticCoefficientMatrix.Row s.B (MatrixCounting.rationalLogWeights q) H →
      EllipticOriginQuarticCoefficientMatrix.Column s.B (MatrixCounting.rationalLogWeights q) H)
    (hdet : (selectedMinor A B a s.B (MatrixCounting.rationalLogWeights q) H S
      (logOrders (logWeights q) (1 / (s.B.theta : ℝ)) s.B.v0)
      (fun j i => LemniscateArithmetic.center (orderCast d (gridMultiplier j)) (p i) (q i)) sel).det ≠ 0) :
    -1 + mean s q H + ((∑ b ∈ Pq, u b) + ∑ b ∈ Pp, u b) *
      ((s.P.A : ℝ) * (1 - s.P.eta) - mean s q H) -
      (Arithmetic.lcmConstant * (1 / (s.B.theta : ℝ)) / s.B.v0 +
        ((∑ b ∈ Pq, u b) + ∑ b ∈ Pp, u b) / wmin) ≤
      Real.log ‖(selectedMinor A B a s.B (MatrixCounting.rationalLogWeights q) H S
        (logOrders (logWeights q) (1 / (s.B.theta : ℝ)) s.B.v0)
        (fun j i => LemniscateArithmetic.center (orderCast d (gridMultiplier j)) (p i) (q i)) sel).det‖ /
          (rowCount s q H * H) := by
  classical
  let w := MatrixCounting.rationalLogWeights q
  let R := EllipticOriginQuarticCoefficientMatrix.Row s.B w H
  let M := rowCount s q H
  let μ := mean s q H
  let F := 1 / (s.B.theta : ℝ)
  let T := logOrders (logWeights q) F s.B.v0
  let x := (s.P.A : ℝ) * (1 - s.P.eta)
  let gain (b : ℕ) := M * H * (u b * (x - μ) - u b / wmin)
  let L (b : ℕ) := ⌈gain b / Real.log (b : ℝ)⌉₊
  have hw : ∀ i, 0 < w i := MatrixCounting.rationalLogWeights_pos q hq
  have hwcast : weights w = logWeights q := funext (MatrixCounting.rationalLogWeights_cast q)
  have hM : (Fintype.card R : ℝ) = M := hrowCount
  have hμ : rowMean (weights w) H (beta : R → _) = μ := by
    rw [hwcast]
    exact hrowMean
  have hwmin' (i : Fin s.B.m) : wmin ≤ (w i : ℝ) := by
    change wmin ≤ weights w i
    rw [hwcast]
    exact hwmin i
  have hθ : 0 < (s.B.theta : ℝ) := by exact_mod_cast s.B.theta_pos
  have hv : 0 < (s.B.v0 : ℝ) := by exact_mod_cast s.B.v0_pos
  have hF : 0 < F := one_div_pos.mpr hθ
  have hq0 (i : Fin s.B.m) : q i ≠ 0 := by have := hq i; omega
  have hwR (i : Fin s.B.m) : 0 < logWeights q i := ceil_log_weight_pos (hq i)
  have hwlog (i : Fin s.B.m) : Real.log (q i : ℝ) ≤ logWeights q i := Nat.le_ceil _
  have hround (b : ℕ) (hb : b ∈ Pq ∪ Pp) (v : Fin s.B.m → ℕ)
      (h : ∀ i, u b * Real.log (q i : ℝ) ≤ valuationWeight b (v i)) (i : Fin s.B.m) :
      u b * ((w i : ℝ) - 1) ≤ (v i).factorization b * Real.log b := by
    rw [show (w i : ℝ) = logWeights q i from congrFun hwcast i]
    have hc := Nat.ceil_lt_add_one (Real.log_natCast_nonneg (q i))
    have hceil : logWeights q i - 1 ≤ Real.log (q i : ℝ) := by
      change (⌈Real.log (q i : ℝ)⌉₊ : ℝ) - 1 ≤ _
      linarith
    exact (mul_le_mul_of_nonneg_left hceil (hu b hb)).trans (h i)
  have hdiv (b : ℕ) (hb : b ∈ Pq ∪ Pp) :
      (b : Order d) ^ L b ∣ (clearedMinor A B a d S T gridMultiplier p q sel).det := by
    have hbase := hprime b hb
    have hassign {J : Type} [Fintype J] (τ : J → Fin s.B.m → ℕ)
        (hτ : ∀ t, weight (weights w) (τ t) ≤ H)
        (hcard : (Fintype.card {t : J // weight (weights w) (τ t) ≤ (s.P.A : ℝ) * H} : ℝ) ≤
          s.P.eta * M)
        (v : Fin s.B.m → ℕ) (hr : ∀ i, u b * Real.log (q i : ℝ) ≤ valuationWeight b (v i))
        (f : R → J) (hf : Function.Injective f) (hsup : ∀ r i, beta r i ≤ τ (f r) i) :
        L b ≤ ∑ r, exponent (fun i => (v i).factorization b) (beta r) (τ (f r)) := by
      have ha := weighted_assignment_exponent hw hH hmin hwmin'
        s.P.A_pos.le τ hτ (by rwa [hM]) b hbase (u b) (hu b hb) _ (hround b hb v hr) f hf hsup
      dsimp only [L, gain, x]
      rw [← hM, ← hμ]
      exact ha
    rcases Finset.mem_union.mp hb with hq' | hp'
    · choose v hv using fun i => Nat.ordProj_dvd (q i) b
      apply denominator_power_dvd A B a d hw S T gridMultiplier p q v (fun i => (q i).factorization b) b (L b) hv sel
      exact hassign (fun t : Label s.B.K (s.B.w0 : ℝ) (weights w) H => t.2.2.2.val)
        (fun t => (mem_realWeightedSimplex (fun i => by exact_mod_cast hw i)).1 t.2.2.2.property)
        (by
          let count (v : Fin s.B.m → ℝ) : ℝ :=
            Fintype.card {t : Label s.B.K (s.B.w0 : ℝ) v H //
              weight v t.2.2.2.val ≤ (s.P.A : ℝ) * H}
          change count (weights w) ≤ s.P.eta * M
          rw [hwcast]
          exact hcardq) q (haq b hq')
    · have hpd (i : Fin s.B.m) : (b : ℤ) ^ (p i).natAbs.factorization b ∣ p i := by
        exact_mod_cast (Int.natCast_dvd.mpr (Nat.ordProj_dvd (p i).natAbs b))
      choose v hv using hpd
      apply numerator_power_dvd A B a d hw S T gridMultiplier p v q
        (fun i => (p i).natAbs.factorization b) b (L b) hv sel
      exact hassign (fun t : NumeratorLabel (s.B.v0 : ℝ) (weights w) H => t.2.val)
        (fun t => (mem_realWeightedSimplex (fun i => by exact_mod_cast hw i)).1 t.2.property)
        (by
          let count (v : Fin s.B.m → ℝ) : ℝ :=
            Fintype.card {t : NumeratorLabel (s.B.v0 : ℝ) v H //
              weight v t.2.val ≤ (s.P.A : ℝ) * H}
          change count (weights w) ≤ s.P.eta * M
          rw [hwcast]
          exact hcardp) (fun i => (p i).natAbs) (hap b hp')
  obtain ⟨z, hz⟩ := rational_prime_power_product_dvd (Pq ∪ Pp) L
    (clearedMinor A B a d S T gridMultiplier p q sel).det hprime hdiv
  let D := EllipticOriginQuarticDeterminantArithmetic.denominator q T
  let J (i : Fin s.B.m) := (∑ r : R, alpha (sel r) i) - ∑ r : R, beta r i
  let Δ := (selectedMinor A B a s.B w H S T
    (fun j i => LemniscateArithmetic.center (orderCast d (gridMultiplier j)) (p i) (q i)) sel).det
  have hcleared := map_clearedMinor_det A B a d S T gridMultiplier p q hq0 sel hdet
  have hD (i : Fin s.B.m) : 0 < D i :=
    EllipticOriginQuarticDeterminantArithmetic.denominator_pos q T hq0 i
  have hpd : 0 < ∏ i, D i ^ J i := Finset.prod_pos fun i _ => pow_pos (hD i) _
  have hpp : 0 < ∏ b ∈ Pq ∪ Pp, (b : ℝ) ^ L b :=
    Finset.prod_pos fun b hb => pow_pos (by exact_mod_cast (hprime b hb).pos) _
  have hzmap := congrArg (orderCast d) hz
  rw [hcleared] at hzmap
  simp only [map_mul, map_pow, map_prod, map_natCast] at hzmap
  change (∏ i, (D i : ℂ) ^ J i) * Δ = (∏ b ∈ Pq ∪ Pp, (b : ℂ) ^ L b) * (z : ℂ) at hzmap
  have hz0 : (z : ℂ) ≠ 0 := by
    intro he
    rw [he, mul_zero] at hzmap
    exact (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (by exact_mod_cast (hD i).ne')) hdet) hzmap
  have hn := Real.log_nonneg (one_le_norm_of_mem_quadraticOrder d z.property hz0)
  have he := congrArg (fun y : ℂ => Real.log ‖y‖) hzmap
  simp only [norm_mul, norm_pow, norm_prod, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (hD _), Complex.norm_natCast] at he
  rw [Real.log_mul hpd.ne' (norm_pos_iff.mpr hdet).ne',
    Real.log_mul hpp.ne' (norm_pos_iff.mpr hz0).ne',
    Real.log_prod (fun i _ => (pow_pos (hD i) _).ne'),
    Real.log_prod (s := Pq ∪ Pp) (f := fun b => (b : ℝ) ^ L b)
      (fun b hb => (pow_pos (by exact_mod_cast (hprime b hb).pos : 0 < (b : ℝ)) _).ne')] at he
  simp only [Real.log_pow] at he
  change (∑ i, (J i : ℝ) * Real.log (D i)) + Real.log ‖Δ‖ =
    (∑ b ∈ Pq ∪ Pp, (L b : ℝ) * Real.log (b : ℝ)) + Real.log ‖(z : ℂ)‖ at he
  have hmatrix := selectedMinor_eq_arithmetic A B a s.B w H S T
    (fun j => orderCast d (gridMultiplier j)) p q sel
  have hdet' := hdet
  change Δ ≠ 0 at hdet'
  dsimp only [Δ] at hdet'
  rw [hmatrix] at hdet'
  have hJ (i : Fin s.B.m) : (J i : ℝ) = grade (fun r : R => alpha (sel r)) beta i := by
    dsimp only [J]
    rw [Nat.cast_sub (sum_beta_le_sum_alpha A B a S T
      (fun r : R => orderCast d (gridMultiplier r.1)) p q taylor
      (fun r => poleX (sel r)) (fun r => poleT (sel r)) beta (fun r => alpha (sel r)) hdet' i)]
    simp only [grade, Nat.cast_sum]
  have hcost0 : 0 ≤ Arithmetic.lcmConstant * F / (s.B.v0 : ℝ) :=
    div_nonneg (mul_nonneg Arithmetic.lcmConstant_pos.le hF.le) hv.le
  have hsumGrade : (∑ i, (J i : ℝ) * logWeights q i) ≤ M * H * (1 - μ) := by
    simp_rw [hJ, ← hwcast]
    rw [sum_grade_mul]
    have hs := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) =>
      EllipticOriginQuarticMinorLower.source_additive_bound s.B w hw H (sel r))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    change (∑ r : R, ∑ i, weights w i * (alpha (sel r) i : ℝ)) ≤ (Fintype.card R : ℝ) * H at hs
    rw [hM] at hs
    let := EllipticOriginQuarticMinorLower.row_nonempty s.B w hw H hH
    have hMH : 0 < M * H := mul_pos (by rw [← hM]; exact_mod_cast Fintype.card_pos)
      (by exact_mod_cast hH)
    rw [← hμ, rowMean, hM]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hMH.ne']
    exact sub_le_sub_right hs _
  have hcost : (∑ i, (J i : ℝ) * Real.log (D i)) ≤
      (1 + Arithmetic.lcmConstant * F / s.B.v0) * (M * H * (1 - μ)) := by
    calc
      _ ≤ ∑ i, (J i : ℝ) * ((1 + Arithmetic.lcmConstant * F / s.B.v0) * logWeights q i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (log_denominator_le q hq0 _ hwR hwlog F s.B.v0 hF hv i) (Nat.cast_nonneg _)
      _ = (1 + Arithmetic.lcmConstant * F / s.B.v0) * ∑ i, (J i : ℝ) * logWeights q i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsumGrade (add_nonneg zero_le_one hcost0)
  have hceil : (∑ b ∈ Pq ∪ Pp, gain b) ≤ ∑ b ∈ Pq ∪ Pp, (L b : ℝ) * Real.log (b : ℝ) :=
    Finset.sum_le_sum fun b hb => (div_le_iff₀ (Real.log_pos
      (by exact_mod_cast (hprime b hb).one_lt))).mp (Nat.le_ceil _)
  have hsum (P : Finset ℕ) : (∑ b ∈ P, gain b) =
      M * H * ((∑ b ∈ P, u b) * (x - μ) - (∑ b ∈ P, u b) / wmin) := by
    simp only [gain, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_div]
  rw [Finset.sum_union hdisj, hsum, hsum] at hceil
  have hμ0 := (EllipticOriginQuarticMinorLower.row_mean_bounds s.B w hw H hH).1
  rw [hμ] at hμ0
  let := EllipticOriginQuarticMinorLower.row_nonempty s.B w hw H hH
  have hMH : 0 < M * H := mul_pos (by rw [← hM]; exact_mod_cast Fintype.card_pos)
    (by exact_mod_cast hH)
  let U := (∑ b ∈ Pq, u b) + ∑ b ∈ Pp, u b
  let E := Arithmetic.lcmConstant * F / (s.B.v0 : ℝ)
  have hGain : M * H * (U * (x - μ) - U / wmin) ≤
      ∑ b ∈ Pq ∪ Pp, (L b : ℝ) * Real.log (b : ℝ) := by
    convert hceil using 1
    dsimp only [U]
    ring
  have hBudget : (∑ i, (J i : ℝ) * Real.log (D i)) ≤ M * H * (1 - μ + E) := by
    refine hcost.trans ?_
    calc
      (1 + E) * (M * H * (1 - μ)) = M * H * (1 - μ + E) - E * (M * H * μ) := by ring
      _ ≤ _ := sub_le_self _ (mul_nonneg hcost0 (mul_nonneg hMH.le hμ0))
  have hLog : (∑ b ∈ Pq ∪ Pp, (L b : ℝ) * Real.log (b : ℝ)) -
      (∑ i, (J i : ℝ) * Real.log (D i)) ≤ Real.log ‖Δ‖ := by
    linarith only [he, hn]
  apply (le_div_iff₀ hMH).2
  change (-1 + μ + U * (x - μ) - (E + U / wmin)) * (M * H) ≤ Real.log ‖Δ‖
  calc
    _ = M * H * (U * (x - μ) - U / wmin) - M * H * (1 - μ + E) := by ring
    _ ≤ M * H * (U * (x - μ) - U / wmin) - (∑ i, (J i : ℝ) * Real.log (D i)) :=
      sub_le_sub_left hBudget _
    _ ≤ _ := (sub_le_sub_right hGain _).trans hLog

end CmPeriodsRidout
