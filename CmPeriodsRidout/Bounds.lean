-- The reduction and bounded-denominator argument is adapted from
-- lemniscate-partly-smooth (Apache-2.0).
import CmPeriodsRidout.Profiles
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Real.Irrational

noncomputable section
namespace CmPeriodsRidout

open FinitePrimes
open scoped BigOperators

/-- The eventual two-sided inequality for reduced rational approximants. -/
def ReducedRidoutBound (x : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 → Nat.Coprime p.natAbs q →
      (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |x - (p : ℝ) / q|

/-- The eventual two-sided inequality for the written rational fraction. -/
def RidoutBound (x : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) <
        |x - (p : ℝ) / q|

private theorem bounded_denominator_gap {x : ℝ} (hx : Irrational x) (Q : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p : ℤ) (q : ℕ), 0 < q → q < Q →
      δ ≤ |x - (p : ℝ) / (q : ℝ)| := by
  classical
  let B := ⌈(|x| + 1) * (Q : ℝ)⌉
  let candidates := insert (0, 0) ((Finset.range Q).product (Finset.Icc (-B) B))
  let error (r : ℕ × ℤ) : ℝ := |x - (r.2 : ℝ) / (r.1 : ℝ)|
  have herror (r : ℕ × ℤ) : 0 < error r := by
    apply abs_pos.mpr
    apply sub_ne_zero.mpr
    have hi := hx.ne_rational r.2 (r.1 : ℤ)
    simpa only [Int.cast_natCast] using hi
  obtain ⟨r, _, hmin⟩ := Finset.exists_min_image candidates error
    ⟨(0, 0), Finset.mem_insert_self _ _⟩
  refine ⟨min 1 (error r), lt_min zero_lt_one (herror r), fun p q hq hQ => ?_⟩
  by_cases he : |x - (p : ℝ) / (q : ℝ)| ≤ 1
  · have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
    have htriangle := abs_sub_abs_le_abs_sub ((p : ℝ) / q) x
    rw [abs_sub_comm ((p : ℝ) / q),
      abs_div, abs_of_pos hqR] at htriangle
    have hp : |(p : ℝ)| ≤ (|x| + 1) * q :=
      (div_le_iff₀ hqR).1 (by linarith only [htriangle, he])
    have hB : |(p : ℝ)| ≤ (B : ℝ) := hp.trans
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast hQ.le)
        (by positivity)).trans (Int.le_ceil _))
    have hpI : |p| ≤ B := by
      apply (Int.cast_le (R := ℝ)).mp
      simpa only [Int.cast_abs] using hB
    have hm : (q, p) ∈ candidates := Finset.mem_insert_of_mem (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hQ, Finset.mem_Icc.mpr (abs_le.mp hpI)⟩)
    exact (min_le_right _ _).trans (hmin _ hm)
  · exact (min_le_left _ _).trans (le_of_not_ge he)

private theorem reduce_fraction (p : ℤ) (q : ℕ) (hp : p ≠ 0) (hq : 0 < q) :
    ∃ (p' : ℤ) (q' : ℕ), p' ≠ 0 ∧ 0 < q' ∧ Nat.Coprime p'.natAbs q' ∧
      p = ((p.natAbs.gcd q : ℕ) : ℤ) * p' ∧ q = p.natAbs.gcd q * q' ∧
      (p : ℝ) / (q : ℝ) = (p' : ℝ) / (q' : ℝ) := by
  let r : ℚ := Rat.divInt p (q : ℤ)
  obtain ⟨c, hcP, hcQ⟩ := Rat.num_den_mk (q := r) (by exact_mod_cast hq.ne') rfl
  have hc0 : 0 < c := by
    have hh : 0 < c * (r.den : ℤ) := hcQ ▸ (by exact_mod_cast hq : (0 : ℤ) < q)
    exact pos_of_mul_pos_left hh (Int.natCast_nonneg _)
  have hp' : r.num ≠ 0 := fun h => hp (by simpa only [h, mul_zero] using hcP)
  have hcA : p.natAbs = c.natAbs * r.num.natAbs := by rw [hcP, Int.natAbs_mul]
  have hcN : q = c.natAbs * r.den := by
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs hcQ
  have hk : p.natAbs.gcd q = c.natAbs := by
    rw [hcA, hcN, Nat.gcd_mul_left, r.reduced.gcd_eq_one, mul_one]
  have hcast : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc0.le
  refine ⟨r.num, r.den, hp', r.den_pos, r.reduced, ?_, hk ▸ hcN, ?_⟩
  · simpa only [hk, hcast] using hcP
  · have he : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
      simp only [r, Rat.cast_divInt, Int.cast_natCast]
    exact he.symm.trans (Rat.cast_def r)

private theorem reduction_rhs_le (S : Finset ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (p p' : ℤ) (q q' k : ℕ) (hP : p = (k : ℤ) * p') (hQ : q = k * q')
    (hk : 0 < k) (hp' : p' ≠ 0) (hq' : 0 < q') :
    (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) ≤
      (smoothPart S p'.natAbs : ℝ) * (smoothPart S q' : ℝ) * (q' : ℝ) ^ (-(2 + ε)) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hqR : 0 < (q' : ℝ) := by exact_mod_cast hq'
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk.ne'
  have hs : (smoothPart S k : ℝ) ≤ k := by exact_mod_cast smoothPart_le S hk
  have hsq : (smoothPart S k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hs _
  have hf : (k : ℝ) ^ 2 * (k : ℝ) ^ (-(2 + ε)) = (k : ℝ) ^ (-ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hkR]
    push_cast
    congr 1
    ring
  have hpow : (k : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk1 (neg_nonpos.mpr hε)
  rw [hP, Int.natAbs_mul, Int.natAbs_natCast, hQ,
    smoothPart_mul S hk.ne' (by simpa using hp'), smoothPart_mul S hk.ne' hq'.ne',
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.mul_rpow hkR.le hqR.le]
  calc
    _ = ((smoothPart S k : ℝ) ^ 2 * (k : ℝ) ^ (-(2 + ε))) *
        ((smoothPart S p'.natAbs : ℝ) * (smoothPart S q' : ℝ) * (q' : ℝ) ^ (-(2 + ε))) := by ring
    _ ≤ ((k : ℝ) ^ 2 * (k : ℝ) ^ (-(2 + ε))) * _ := by gcongr
    _ ≤ _ := by rw [hf]; exact mul_le_of_le_one_left (by positivity) hpow

theorem ridout_of_reduced {x : ℝ} (hx : Irrational x) (hred : ReducedRidoutBound x) :
    RidoutBound x := by
  intro S ε hε
  obtain ⟨Q₀, _, hred⟩ := hred S ε hε
  obtain ⟨δ, hδ, hsep⟩ := bounded_denominator_gap hx Q₀
  have hxabs : 0 < |x| := abs_pos.mpr (by simpa using hx.ne_int 0)
  obtain ⟨Q₁, hsmall⟩ := eventually_small_negative_power hε
    (lt_min (show (0 : ℝ) < 1 / 2 by norm_num) (div_pos hδ (mul_pos (by norm_num : (0 : ℝ) < 2) hxabs)))
  refine ⟨max 2 Q₁, le_max_left _ _, fun p q hq hp => ?_⟩
  have hq0 : 0 < q := by have := (le_max_left 2 Q₁).trans hq; omega
  have hk : 0 < p.natAbs.gcd q := Nat.gcd_pos_of_pos_right _ hq0
  obtain ⟨p', q', hp', hq', hcop, hpK, hqK, he⟩ := reduce_fraction p q hp hq0
  by_cases hQ₀ : Q₀ ≤ q'
  · have hr := hred p' q' hQ₀ hp' hcop
    rw [he]
    exact (reduction_rhs_le S hε.le p p' q q' _ hpK hqK hk hp' hq').trans_lt hr
  · by_contra! hle
    have h := hle.trans (twosided_rhs_le S ε p q hp hq0)
    have hqsmall := hsmall q ((le_max_right _ _).trans hq)
    have ht := abs_sub_abs_le_abs_sub ((p : ℝ) / (q : ℝ)) x
    rw [abs_sub_comm] at ht
    have hb := mul_le_mul_of_nonneg_left (hqsmall.trans_le (min_le_left _ _)).le
      (abs_nonneg ((p : ℝ) / (q : ℝ)))
    have hr : |(p : ℝ) / (q : ℝ)| ≤ 2 * |x| := by linarith only [h, ht, hb]
    have hh := (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hxabs)).mp
      (hqsmall.trans_le (min_le_right _ _))
    have herr : |x - (p : ℝ) / (q : ℝ)| < δ :=
      (h.trans (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans_lt
        (by simpa only [mul_comm] using hh)
    exact (not_lt_of_ge (hsep p' q' hq' (lt_of_not_ge hQ₀))) (he ▸ herr)

/-- Both the numerator and denominator have prime support in the given set. -/
def SUnitRidoutBound (x : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ (p : ℤ) (q : ℕ), Q ≤ q → p ≠ 0 →
      p.natAbs.primeFactors ⊆ S → q.primeFactors ⊆ S →
      (q : ℝ) ^ (-ε) < |x - (p : ℝ) / q|

theorem s_unit_of_ridout {x : ℝ} (hx : x ≠ 0) (h : RidoutBound x) :
    SUnitRidoutBound x := by
  intro S ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have hxabs := abs_pos.mpr hx
  obtain ⟨Q₀, hQ₀, hb⟩ := h S (ε / 2) hε2
  obtain ⟨Q₁, hsmall⟩ := eventually_small_negative_power hε2 (lt_min (by norm_num : (0 : ℝ) < 1)
    (by positivity : 0 < |x| / 2))
  refine ⟨max Q₀ Q₁, hQ₀.trans (le_max_left _ _), fun p q hq hp hps hqs => ?_⟩
  have hq0 : 0 < q := zero_lt_two.trans_le (hQ₀.trans ((le_max_left _ _).trans hq))
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hl := hb p q ((le_max_left _ _).trans hq) hp
  rw [smoothPart_eq_self_of_primeFactors_subset (Int.natAbs_pos.mpr hp) hps,
    smoothPart_eq_self_of_primeFactors_subset hq0 hqs] at hl
  let E := (q : ℝ) ^ (-(ε / 2))
  have hE : E < min 1 (|x| / 2) := hsmall q ((le_max_right _ _).trans hq)
  have hE0 : 0 < E := Real.rpow_pos_of_pos hqR _
  have hEE : (q : ℝ) ^ (-ε) = E * E := by
    dsimp only [E]
    rw [← Real.rpow_add hqR]
    congr 1
    ring
  have hre : (p.natAbs : ℝ) * (q : ℝ) * (q : ℝ) ^ (-(2 + ε / 2)) =
      |(p : ℝ) / (q : ℝ)| * E := by
    rw [Nat.cast_natAbs, Int.cast_abs, abs_div, abs_of_pos hqR]
    dsimp only [E]
    rw [div_eq_mul_inv (|(p : ℝ)|) (q : ℝ), ← Real.rpow_neg_one, mul_assoc, mul_assoc, ← Real.rpow_add hqR]
    nth_rw 1 [← Real.rpow_one (q : ℝ)]
    rw [← Real.rpow_add hqR]
    congr 2
    ring
  rw [hEE]
  rw [hre] at hl
  by_contra! herr
  have hclose : |x - (p : ℝ) / q| < |x| / 2 :=
    (herr.trans (mul_le_of_le_one_left hE0.le (hE.trans_le (min_le_left _ _)).le)).trans_lt
      (hE.trans_le (min_le_right _ _))
  have ht := abs_sub_abs_le_abs_sub x ((p : ℝ) / q)
  have hratio : |x| / 2 ≤ |(p : ℝ) / q| := by linarith only [ht, hclose]
  exact (not_lt_of_ge herr) ((mul_le_mul_of_nonneg_right
    ((hE.trans_le (min_le_right _ _)).le.trans hratio) hE0.le).trans_lt hl)

theorem denominator_ridout_of_ridout {x : ℝ} (hx : x ≠ 0) (h : RidoutBound x) :
    DenominatorRidoutBound x := by
  intro S ε hε
  obtain ⟨Q, hQ, hbound⟩ := h S ε hε
  obtain ⟨Q', hsmall⟩ := eventually_small_negative_power (by linarith : 0 < 1 + ε) (abs_pos.mpr hx)
  refine ⟨max Q Q', hQ.trans (le_max_left _ _), fun q hq p => ?_⟩
  have hq0 := zero_lt_two.trans_le (hQ.trans ((le_max_left _ _).trans hq))
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  by_cases hp : p = 0
  · subst p
    simp only [Int.cast_zero, zero_div, sub_zero]
    calc
      _ ≤ (q : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by gcongr; exact_mod_cast smoothPart_le S hq0
      _ = (q : ℝ) ^ (-(1 + ε)) := by
        nth_rw 1 [← Real.rpow_one (q : ℝ)]
        rw [← Real.rpow_add hqR]
        congr 1
        ring
      _ < _ := hsmall q ((le_max_right _ _).trans hq)
  · have hpos : (1 : ℝ) ≤ smoothPart S p.natAbs := by
      exact_mod_cast smoothPart_pos S p.natAbs
    have hs : (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) ≤
        (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by
      calc
        _ = 1 * (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by ring
        _ ≤ _ := by gcongr
    exact hs.trans_lt (hbound p q ((le_max_left _ _).trans hq) hp)


theorem fixed_base_of_denominator {x : ℝ} (h : DenominatorRidoutBound x)
    (b : ℕ) (hb : 2 ≤ b) : FixedBaseLowerBound x b := by
  intro δ ν _ _ hν
  let ε := ν - (1 + δ)
  have hε : 0 < ε := sub_pos.mpr hν
  obtain ⟨Q, hQ, hlower⟩ := h b.primeFactors ε hε
  refine ⟨Q, fun c n hc hq hpart p => ?_⟩
  let q := c * b ^ n
  have hq0 : 0 < q := zero_lt_two.trans_le (hQ.trans hq)
  have hcR : 0 < (c : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hc)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hb0 : b ≠ 0 := by omega
  have hbn : smoothPart b.primeFactors (b ^ n) = b ^ n := by
    apply smoothPart_eq_self_of_primeFactors_subset (pow_pos (Nat.pos_of_ne_zero hb0) _)
    by_cases hn : n = 0
    · simp [hn]
    · rw [Nat.primeFactors_pow b hn]
  have hs : (q : ℝ) ≤ (c : ℝ) * (smoothPart b.primeFactors q : ℝ) := by
    dsimp only [q]
    rw [smoothPart_mul _ (by omega : c ≠ 0) (pow_ne_zero _ hb0), hbn]
    push_cast
    have hs0 : (1 : ℝ) ≤ smoothPart b.primeFactors c := by
      exact_mod_cast smoothPart_pos b.primeFactors c
    calc
      _ = (c : ℝ) * (1 * (b : ℝ) ^ n) := by ring
      _ ≤ _ := by gcongr
  have hpow : (q : ℝ) ^ (1 - δ) ≤ smoothPart b.primeFactors q := by
    rw [Real.rpow_sub hqR, Real.rpow_one]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hqR _)).mpr
      (hs.trans (by
        rw [mul_comm (smoothPart b.primeFactors q : ℝ)]
        exact mul_le_mul_of_nonneg_right hpart (Nat.cast_nonneg _)))
  exact (calc
    (q : ℝ) ^ (-ν) = (q : ℝ) ^ (1 - δ) * (q : ℝ) ^ (-(2 + ε)) := by
      rw [← Real.rpow_add hqR]
      congr 1
      dsimp only [ε]
      ring
    _ ≤ (smoothPart b.primeFactors q : ℝ) * (q : ℝ) ^ (-(2 + ε)) := by gcongr).trans_lt
      (hlower q hq p)

/-- The irrationality exponent computed on the written denominators b^n. -/
def fixedBaseExponent (x : ℝ) (b : ℕ) : ℝ :=
  sSup {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
    |x - (p : ℝ) / (b : ℝ) ^ n| < ((b : ℝ) ^ n) ^ (-ν)}

theorem fixed_base_exponent_eq_one {x : ℝ} {b : ℕ} (hb : 2 ≤ b)
    (h : FixedBaseLowerBound x b) : fixedBaseExponent x b = 1 := by
  let A : Set ℝ := {ν : ℝ | 0 < ν ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℤ,
    |x - (p : ℝ) / (b : ℝ) ^ n| < ((b : ℝ) ^ n) ^ (-ν)}
  have hbR : 0 < (b : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hb)
  have hs : (1 : ℝ) ∈ A := by
    refine ⟨zero_lt_one, fun N => ⟨N, le_rfl, ⌊(b : ℝ) ^ N * x⌋, ?_⟩⟩
    have hq := pow_pos hbR N
    rw [Real.rpow_neg_one, ← one_div, lt_div_iff₀ hq]
    have he : (x - (⌊(b : ℝ) ^ N * x⌋ : ℝ) / (b : ℝ) ^ N) * (b : ℝ) ^ N =
        (b : ℝ) ^ N * x - (⌊(b : ℝ) ^ N * x⌋ : ℝ) := by field_simp
    calc
      _ = |(x - (⌊(b : ℝ) ^ N * x⌋ : ℝ) / (b : ℝ) ^ N) * (b : ℝ) ^ N| := by
        rw [abs_mul, abs_of_pos hq]
      _ < _ := by
        rw [he, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
        linarith [Int.lt_floor_add_one ((b : ℝ) ^ N * x)]
  have hUpper : (1 : ℝ) ∈ upperBounds A := by
    intro ν hν
    by_contra! hlt
    obtain ⟨Q, hQ⟩ := h 0 ν le_rfl (by norm_num) (by simpa using hlt)
    obtain ⟨n, hn, p, hp⟩ := hν.2 Q
    have hqn : Q ≤ 1 * b ^ n := by
      simpa only [one_mul] using hn.trans
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hb n))
    have hl := hQ 1 n le_rfl hqn (by simp) p
    norm_num at hl
    exact (not_lt_of_ge hl.le) hp
  exact le_antisymm (csSup_le ⟨1, hs⟩ hUpper) (le_csSup ⟨1, hUpper⟩ hs)

end CmPeriodsRidout
