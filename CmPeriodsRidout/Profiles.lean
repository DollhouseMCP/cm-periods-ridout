-- Adapted from the Apache-2.0 lemniscate-partly-smooth profile argument.
import CmPeriodsRidout.FinitePrimes
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

namespace CmPeriodsRidout

open Filter Set FinitePrimes
open scoped Topology BigOperators

theorem smoothPart_le (S : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    smoothPart S n ≤ n := Nat.le_of_dvd hn (smoothPart_dvd S hn.ne')

theorem smoothPart_mul (S : Finset ℕ) {n m : ℕ} (hn : n ≠ 0) (hm : m ≠ 0) :
    smoothPart S (n * m) = smoothPart S n * smoothPart S m := by
  simp only [smoothPart, Nat.factorization_mul hn hm, Finsupp.add_apply, pow_add,
    Finset.prod_mul_distrib]

private theorem log_smoothPart (S : Finset ℕ) (n : ℕ) :
    Real.log (smoothPart S n : ℝ) = ∑ b ∈ S.filter Nat.Prime, valuationWeight b n := by
  simp only [smoothPart, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_prod (fun b hb => (pow_ne_zero _ (by
    exact_mod_cast (Finset.mem_filter.mp hb).2.ne_zero)))]
  simp only [valuationWeight, Real.log_pow]

private theorem valuationWeight_nonneg (b n : ℕ) : 0 ≤ valuationWeight b n :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg b)

private theorem log_smoothPart_le (S : Finset ℕ) {n : ℕ} (hn : 0 < n) :
    Real.log (smoothPart S n : ℝ) ≤ Real.log (n : ℝ) :=
  Real.log_le_log (by exact_mod_cast smoothPart_pos S n)
    (by exact_mod_cast smoothPart_le S hn)

/-- The smooth factors of both integers are bounded by the heights. -/
theorem twosided_rhs_le (S : Finset ℕ) (ε : ℝ) (p : ℤ) (q : ℕ)
    (hp : p ≠ 0) (hq : 0 < q) :
    (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) ≤
      |(p : ℝ) / q| * (q : ℝ) ^ (-ε) := by
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hpR : (smoothPart S p.natAbs : ℝ) ≤ |(p : ℝ)| := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast smoothPart_le S (Int.natAbs_pos.mpr hp)
  have hsq : (smoothPart S q : ℝ) ≤ q := by exact_mod_cast smoothPart_le S hq
  calc
    _ ≤ |(p : ℝ)| * (q : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by gcongr
    _ = _ := by
      rw [abs_div, abs_of_pos hqR, div_eq_mul_inv, ← Real.rpow_neg_one,
        mul_assoc, mul_assoc, ← Real.rpow_add hqR]
      nth_rw 1 [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hqR]
      congr 2
      ring

theorem eventually_small_negative_power {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → (q : ℝ) ^ (-ε) < δ := by
  exact eventually_atTop.mp
    (((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds hδ))

set_option maxHeartbeats 900000 in
private theorem ratios_tendsto {x ε : ℝ} (hε : 0 < ε) (S : Finset ℕ)
    (p : ℕ → ℤ) (q : ℕ → ℕ) (hqt : Tendsto q atTop atTop)
    (hp : ∀ n, p n ≠ 0) (hq : ∀ n, 2 ≤ q n)
    (he : ∀ n, |x - (p n : ℝ) / q n| ≤
      (smoothPart S (p n).natAbs : ℝ) * (smoothPart S (q n) : ℝ) * (q n : ℝ) ^ (-(2 + ε))) :
    Tendsto (fun n => (p n : ℝ) / (q n : ℝ)) atTop (𝓝 x) := by
  let r (n : ℕ) := (p n : ℝ) / (q n : ℝ)
  have ht := (tendsto_rpow_neg_atTop hε).comp (tendsto_natCast_atTop_atTop.comp hqt)
  have hs (n : ℕ) : |x - r n| ≤ |r n| * (q n : ℝ) ^ (-ε) :=
    (he n).trans (twosided_rhs_le S ε (p n) (q n) (hp n) (by have := hq n; omega))
  have hsmall : ∀ᶠ n in atTop, |x - r n| ≤
      2 * |x| * (q n : ℝ) ^ (-ε) := by
    filter_upwards [ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with n hn
    have hn' : (q n : ℝ) ^ (-ε) < 1 / 2 := hn
    have htriangle := abs_sub_abs_le_abs_sub (r n) x
    rw [abs_sub_comm] at htriangle
    have hr : |r n| ≤ 2 * |x| := by
      have hh := mul_le_mul_of_nonneg_left hn'.le (abs_nonneg (r n))
      linarith only [htriangle, hs n, hh]
    exact (hs n).trans (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hzero : Tendsto (fun n => |x - r n|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) hsmall
      (by simpa only [mul_zero, Function.comp_apply] using ht.const_mul (2 * |x|))
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq, abs_sub_comm] using hzero)

private theorem valuation_div_log_mem_Icc (b n : ℕ) (hn : 0 < n) :
    valuationWeight b n / Real.log (n : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have hle : valuationWeight b n ≤ Real.log (n : ℝ) := by
    by_cases hb : Nat.Prime b
    · simpa [log_smoothPart, Finset.filter_singleton, hb] using log_smoothPart_le {b} hn
    · simpa [valuationWeight, Nat.factorization_eq_zero_of_not_prime n hb] using
        Real.log_natCast_nonneg n
  refine ⟨div_nonneg (valuationWeight_nonneg b n) (Real.log_natCast_nonneg n), ?_⟩
  obtain hn1 | hn2 := eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hn.ne')
  · simp [← hn1, valuationWeight]
  · exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast hn2))).2 (by simpa using hle)

set_option maxHeartbeats 1000000 in
/-- The compactness step fixes a real lower profile for each active prime on
each side, together with the displacement exponent, before EPA is invoked. -/
theorem profiles_of_unbounded {x : ℝ} (hx : x ≠ 0) (S : Finset ℕ) (ε : ℝ) (hε : 0 < ε)
    (hbad : ∀ Q : ℕ, ∃ (p : ℤ) (q : ℕ), Q ≤ q ∧ p ≠ 0 ∧ Nat.Coprime p.natAbs q ∧
      |x - (p : ℝ) / q| ≤
        (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε))) :
    ∃ (Pq Pp : Finset ℕ) (a : ℕ → ℝ) (ν : ℝ),
      Disjoint Pq Pp ∧ (∀ b ∈ Pq ∪ Pp, Nat.Prime b) ∧ (∀ b ∈ Pq ∪ Pp, 0 ≤ a b) ∧
      0 ≤ ν ∧ 2 < ν + ((∑ b ∈ Pq, a b) + ∑ b ∈ Pp, a b) ∧
      ∀ Q : ℕ, ∃ (p : ℤ) (q : ℕ), Q ≤ q ∧ p ≠ 0 ∧
        |x - (p : ℝ) / q| ≤ (q : ℝ) ^ (-ν) ∧
        (∀ b ∈ Pq, a b * Real.log (q : ℝ) ≤ valuationWeight b q) ∧
        (∀ b ∈ Pp, a b * Real.log (q : ℝ) ≤ valuationWeight b p.natAbs) := by
  classical
  choose p q hq hp hcop he using fun n : ℕ => hbad (n + 2)
  have hq2 (n : ℕ) : 2 ≤ q n := by have := hq n; omega
  have hqt : Tendsto q atTop atTop :=
    tendsto_atTop_mono (fun n => (Nat.le_add_right n 2).trans (hq n)) tendsto_id
  let r (n : ℕ) := (p n : ℝ) / (q n : ℝ)
  have hr : Tendsto r atTop (𝓝 x) := ratios_tendsto hε S p q hqt hp hq2 he
  have hq1 (n : ℕ) : 1 < (q n : ℝ) := by exact_mod_cast (show 1 < q n by have := hq2 n; omega)
  have hlogq : Tendsto (fun n => Real.log (q n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hqt)
  have hlogr : Tendsto (fun n => Real.log (r n)) atTop (𝓝 (Real.log x)) :=
    (Real.continuousAt_log hx).tendsto.comp hr
  have hxabs : 0 < |x| := abs_pos.mpr hx
  have hrpos : ∀ᶠ n in atTop, |x| / 2 < |r n| :=
    hr.abs.eventually (Ioi_mem_nhds (by linarith))
  have hpq (n : ℕ) : ((p n).natAbs : ℝ) = |r n| * (q n : ℝ) := by
    have hqR := zero_lt_one.trans (hq1 n)
    rw [Nat.cast_natAbs, Int.cast_abs, show (p n : ℝ) = r n * (q n : ℝ) by
      dsimp [r]
      field_simp, abs_mul, abs_of_pos hqR]
  have hp1 : ∀ᶠ n in atTop, 1 < ((p n).natAbs : ℝ) := by
    have ht : Tendsto (fun n => (q n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hqt
    filter_upwards [hrpos, ht.eventually_gt_atTop (2 / |x|)] with n hn hq'
    rw [hpq]
    have hb : 1 < (|x| / 2) * (q n : ℝ) := by
      have hh := (div_lt_iff₀ hxabs).mp hq'
      nlinarith only [hh]
    exact hb.trans (mul_lt_mul_of_pos_right hn (zero_lt_one.trans (hq1 n)))
  have hratio : Tendsto (fun n => Real.log ((p n).natAbs : ℝ) / Real.log (q n : ℝ))
      atTop (𝓝 1) := by
    have ht := (hlogr.mul hlogq.inv_tendsto_atTop).const_add (1 : ℝ)
    apply (show Tendsto (fun n => 1 + Real.log (r n) * (Real.log (q n : ℝ))⁻¹) atTop (𝓝 1)
      by simpa only [mul_zero, add_zero, Pi.inv_apply] using ht).congr'
    filter_upwards [hrpos] with n hn
    have hqR := zero_lt_one.trans (hq1 n)
    have hrR : 0 < |r n| := (by positivity : 0 < |x| / 2).trans hn
    rw [hpq n, Real.log_mul hrR.ne' hqR.ne']
    rw [Real.log_abs]
    field_simp [(Real.log_pos (hq1 n)).ne']
    ring


  let P := S.filter Nat.Prime
  let J := ↥P × Bool
  let height (s : Bool) (n : ℕ) := if s then (p n).natAbs else q n
  let shares (n : ℕ) (b : J) :=
    valuationWeight b.1.val (height b.2 n) / Real.log (height b.2 n : ℝ)
  have hheight (s : Bool) (n : ℕ) : 0 < height s n := by
    cases s
    · exact (by have := hq2 n; omega : 0 < q n)
    · exact Int.natAbs_pos.mpr (hp n)
  have hbox (n : ℕ) : shares n ∈ Icc (0 : J → ℝ) 1 := by
    exact ⟨fun b => (valuation_div_log_mem_Icc b.1 (height b.2 n) (hheight b.2 n)).1,
      fun b => (valuation_div_log_mem_Icc b.1 (height b.2 n) (hheight b.2 n)).2⟩
  obtain ⟨u, hu, φ, hφ, huφ⟩ := isCompact_Icc.tendsto_subseq hbox
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  let limit (s : Bool) (b : ℕ) : ℝ := if hb : b ∈ P then u (⟨b, hb⟩, s) else 0
  have hlimit (s : Bool) (b : ℕ) (hb : b ∈ P) :
      Tendsto (fun n => valuationWeight b (height s (φ n)) / Real.log (q (φ n) : ℝ))
        atTop (𝓝 (limit s b)) := by
    have ht := ((continuous_apply (⟨b, hb⟩, s)).continuousAt.tendsto).comp huφ
    rw [show limit s b = u (⟨b, hb⟩, s) by simp [limit, hb]]
    cases s
    · exact ht
    · apply (show Tendsto (fun n => shares (φ n) (⟨b, hb⟩, true) *
            (Real.log ((p (φ n)).natAbs : ℝ) / Real.log (q (φ n) : ℝ))) atTop
          (𝓝 (u (⟨b, hb⟩, true))) by simpa only [mul_one, Function.comp_apply] using ht.mul (hratio.comp hφt)).congr'
      filter_upwards [hφt.eventually hp1] with n hn
      change valuationWeight b (p (φ n)).natAbs / Real.log ((p (φ n)).natAbs : ℝ) *
        (Real.log ((p (φ n)).natAbs : ℝ) / Real.log (q (φ n) : ℝ)) = _
      have hpL : Real.log ((p (φ n)).natAbs : ℝ) ≠ 0 := (Real.log_pos hn).ne'
      rw [show height true (φ n) = (p (φ n)).natAbs from rfl]
      field_simp [hpL, (Real.log_pos (hq1 (φ n))).ne']
  have hl0 (s : Bool) (b : ℕ) (hb : b ∈ P) : 0 ≤ limit s b := by
    simpa only [limit, dite_eq_left hb, Pi.zero_apply] using hu.1 (⟨b, hb⟩, s)
  let Pq := P.filter (fun b => 0 < limit false b)
  let Pp := P.filter (fun b => 0 < limit true b)
  have hdisj : Disjoint Pq Pp := by
    apply Finset.disjoint_left.mpr
    intro b hbq hbp
    obtain ⟨hb, hbq⟩ := Finset.mem_filter.mp hbq
    have hbp := (Finset.mem_filter.mp hbp).2
    have hb' := (Finset.mem_filter.mp hb).2
    have hqev := (hlimit false b hb).eventually (Ioi_mem_nhds hbq)
    have hpev := (hlimit true b hb).eventually (Ioi_mem_nhds hbp)
    obtain ⟨n, hqn, hpn⟩ := (hqev.and hpev).exists
    have hlog := Real.log_pos (hq1 (φ n))
    have dvd_of_share (m : ℕ) (hm : m ≠ 0)
        (h : 0 < valuationWeight b m / Real.log (q (φ n) : ℝ)) : b ∣ m := by
      apply (hb'.dvd_iff_one_le_factorization hm).2
      by_contra! hn
      simp [valuationWeight, Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hn)] at h
    have hdq := dvd_of_share (q (φ n)) (by have := hq2 (φ n); omega) hqn
    have hdp := dvd_of_share (p (φ n)).natAbs (by simpa using hp (φ n)) hpn
    exact hb'.not_dvd_one (by simpa only [(hcop (φ n)).gcd_eq_one] using Nat.dvd_gcd hdp hdq)
  let Uq := ∑ b ∈ P, limit false b
  let Up := ∑ b ∈ P, limit true b
  let U := Uq + Up
  have hsumlim (s : Bool) :
      Tendsto (fun n => Real.log (smoothPart S (height s (φ n)) : ℝ) / Real.log (q (φ n) : ℝ))
        atTop (𝓝 (∑ b ∈ P, limit s b)) := by
    simpa only [log_smoothPart, P, Finset.sum_div] using
      tendsto_finsetSum P (fun b hb => hlimit s b hb)
  have hUq : Uq ≤ 1 := le_of_tendsto_of_tendsto' (hsumlim false) tendsto_const_nhds (fun n => by
    apply (div_le_iff₀ (Real.log_pos (hq1 (φ n)))).2
    simpa only [height, Bool.false_eq_true, ite_false, one_mul] using
      log_smoothPart_le S (hheight false (φ n)))
  have hUp : Up ≤ 1 := le_of_tendsto_of_tendsto' (hsumlim true) (hratio.comp hφt) (fun n => by
    apply div_le_div_of_nonneg_right _ (Real.log_natCast_nonneg _)
    exact log_smoothPart_le S (hheight true (φ n)))
  have hU : U ≤ 2 := by dsimp [U]; linarith
  let slack := min (1 / 2 : ℝ) (ε / 8)
  have hsl : 0 < slack := lt_min (by norm_num) (by positivity)
  have hsl1 : slack ≤ 1 / 2 := min_le_left _ _
  have hsle : slack ≤ ε / 8 := min_le_right _ _
  let a (b : ℕ) := (1 - slack) * (limit false b + limit true b)
  let ν := 2 + ε / 2 - U
  have hν : 0 < ν := by dsimp [ν]; linarith
  have hsumactive (s : Bool) :
      (∑ b ∈ P.filter (fun b => 0 < limit s b), limit s b) = ∑ b ∈ P, limit s b := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro b hb hn
    have hnb : ¬ 0 < limit s b := fun h => hn (Finset.mem_filter.mpr ⟨hb, h⟩)
    exact le_antisymm (le_of_not_gt hnb) (hl0 s b hb)
  have hside (s : Bool) {b : ℕ} (hb : b ∈ P.filter (fun b => 0 < limit s b)) :
      a b = (1 - slack) * limit s b := by
    have hbP := (Finset.mem_filter.mp hb).1
    have hd := Finset.disjoint_left.mp hdisj
    cases s with
    | false =>
      have hz : limit true b = 0 := le_antisymm (le_of_not_gt (fun h =>
        hd hb (Finset.mem_filter.mpr ⟨hbP, h⟩))) (hl0 _ _ hbP)
      simp [a, hz]
    | true =>
      have hz : limit false b = 0 := le_antisymm (le_of_not_gt (fun h =>
        hd (Finset.mem_filter.mpr ⟨hbP, h⟩) hb)) (hl0 _ _ hbP)
      simp [a, hz]
  have hva (s : Bool) : (∑ b ∈ P.filter (fun b => 0 < limit s b), a b) =
      (1 - slack) * (∑ b ∈ P, limit s b) := by
    rw [← hsumactive s, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => hside s hb
  have heff : 2 < ν + ((∑ b ∈ Pq, a b) + ∑ b ∈ Pp, a b) := by
    change 2 < ν + ((∑ b ∈ P.filter _, a b) + ∑ b ∈ P.filter _, a b)
    rw [hva false, hva true]
    have hh := mul_le_mul_of_nonneg_left hU hsl.le
    dsimp only [ν, U, Uq, Up] at *
    nlinarith only [hh, hsle, hε]
  have hprofile (s : Bool) : ∀ᶠ n in atTop,
      ∀ b ∈ P.filter (fun b => 0 < limit s b),
        a b * Real.log (q (φ n) : ℝ) ≤ valuationWeight b (height s (φ n)) := by
    apply (eventually_all_finset _).2
    intro b hb
    obtain ⟨hbP, hbpos⟩ := Finset.mem_filter.mp hb
    have ha : a b < limit s b := by
      rw [hside s hb]
      nlinarith only [mul_pos hsl hbpos]
    filter_upwards [(hlimit s b hbP).eventually (Ioi_mem_nhds ha)] with n hn
    exact ((le_div_iff₀ (Real.log_pos (hq1 (φ n)))).mp hn.le)
  have herror : ∀ᶠ n in atTop, |x - (p (φ n) : ℝ) / (q (φ n) : ℝ)| ≤
      (q (φ n) : ℝ) ^ (-ν) := by
    have hUlim := (hsumlim false).add (hsumlim true)
    have hlt : U < U + ε / 2 := by linarith
    filter_upwards [hUlim.eventually (Iio_mem_nhds hlt)] with n hn
    have hqR := zero_lt_one.trans (hq1 (φ n))
    have hlog := Real.log_pos (hq1 (φ n))
    have hn' : Real.log (smoothPart S (q (φ n)) : ℝ) / Real.log (q (φ n) : ℝ) +
        Real.log (smoothPart S (p (φ n)).natAbs : ℝ) / Real.log (q (φ n) : ℝ) < U + ε / 2 := hn
    rw [← add_div] at hn'
    have hh := (div_lt_iff₀ hlog).mp hn'
    refine (he (φ n)).trans ?_
    rw [← Real.exp_log (by exact_mod_cast smoothPart_pos S (p (φ n)).natAbs :
        0 < (smoothPart S (p (φ n)).natAbs : ℝ)),
      ← Real.exp_log (by exact_mod_cast smoothPart_pos S (q (φ n)) :
        0 < (smoothPart S (q (φ n)) : ℝ)), Real.rpow_def_of_pos hqR,
      Real.rpow_def_of_pos hqR, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [ν]
    nlinarith only [hh]
  refine ⟨Pq, Pp, a, ν, hdisj, ?_, ?_, hν.le, heff, fun Q => ?_⟩
  · intro b hb
    have hsub := (Finset.mem_union.mp hb).elim (fun h => (Finset.mem_filter.mp h).1)
      (fun h => (Finset.mem_filter.mp h).1)
    exact (Finset.mem_filter.mp hsub).2
  · intro b hb
    have hsub := (Finset.mem_union.mp hb).elim (fun h => (Finset.mem_filter.mp h).1)
      (fun h => (Finset.mem_filter.mp h).1)
    exact mul_nonneg (by linarith only [hsl1]) (add_nonneg (hl0 _ _ hsub) (hl0 _ _ hsub))
  · obtain ⟨n, hQ, he, hq, hp'⟩ :=
      (((hqt.comp hφt).eventually_ge_atTop Q).and
        (herror.and ((hprofile false).and (hprofile true)))).exists
    exact ⟨p (φ n), q (φ n), hQ, hp (φ n), he, hq, hp'⟩

end CmPeriodsRidout
