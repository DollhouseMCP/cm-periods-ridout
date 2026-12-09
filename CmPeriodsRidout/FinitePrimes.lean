-- Adapted from ArctanPartlySmooth/FinitePrimes.lean at 97c7f2f.
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CmPeriodsRidout.FinitePrimes

open Filter
open scoped BigOperators

/-- Logarithmic contribution of a single rational prime to an integer. -/
noncomputable def valuationWeight (b n : ℕ) : ℝ := (n.factorization b : ℝ) * Real.log (b : ℝ)

/-- The product of the full prime powers of `q` belonging to `S`. -/
def smoothPart (S : Finset ℕ) (q : ℕ) : ℕ :=
  ∏ p ∈ S.filter Nat.Prime, p ^ q.factorization p

def cofactorPart (S : Finset ℕ) (q : ℕ) : ℕ :=
  q / smoothPart S q

def FixedBaseLowerBound (x : ℝ) (b : ℕ) : Prop :=
  ∀ δ ν : ℝ, 0 ≤ δ → δ ≤ 1 → 1 + δ < ν →
    ∃ Q : ℕ, ∀ c n : ℕ, 1 ≤ c → Q ≤ c * b ^ n →
      (c : ℝ) ≤ ((c * b ^ n : ℕ) : ℝ) ^ δ → ∀ p : ℤ,
        ((c * b ^ n : ℕ) : ℝ) ^ (-ν) < |x - (p : ℝ) / ((c * b ^ n : ℕ) : ℝ)|

/-- Uniform denominator Ridout bound. For every finite set `S` and `ε > 0`,
`|x - p / q| > s_S(q) * q ^ (-(2 + ε))` for all sufficiently large `q` and all `p : ℤ`. -/
def DenominatorRidoutBound (x : ℝ) : Prop :=
  ∀ S : Finset ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε)) < |x - (p : ℝ) / q|

theorem smoothPart_eq_prod (S : Finset ℕ) (q : ℕ) :
    smoothPart S q = ∏ p ∈ S, p ^ q.factorization p := by
  unfold smoothPart
  apply Finset.prod_subset (Finset.filter_subset _ _)
  intro p hp hnot
  have hp' : ¬ Nat.Prime p := fun h => hnot (Finset.mem_filter.mpr ⟨hp, h⟩)
  simp [Nat.factorization_eq_zero_of_not_prime q hp']

theorem smoothPart_pos (S : Finset ℕ) (q : ℕ) : 0 < smoothPart S q := by
  unfold smoothPart
  exact Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos _

theorem smoothPart_dvd (S : Finset ℕ) {q : ℕ} (hq : q ≠ 0) : smoothPart S q ∣ q := by
  have hsplit : smoothPart S q =
      ∏ p ∈ (S.filter Nat.Prime) ∩ q.primeFactors, p ^ q.factorization p := by
    unfold smoothPart
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hnot
    have hnotmem : p ∉ q.primeFactors := fun hqmem => hnot (Finset.mem_inter.mpr ⟨hp, hqmem⟩)
    have hz : q.factorization p = 0 := by
      by_contra hne
      exact hnotmem (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
    simp [hz]
  rw [hsplit]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hq]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right

theorem cofactorPart_mul_smoothPart (S : Finset ℕ) {q : ℕ} (hq : q ≠ 0) :
    cofactorPart S q * smoothPart S q = q :=
  Nat.div_mul_cancel (smoothPart_dvd S hq)

theorem cofactorPart_pos (S : Finset ℕ) {q : ℕ} (hq : 0 < q) : 0 < cofactorPart S q := by
  by_contra h
  have h0 : cofactorPart S q = 0 := by omega
  have heq := cofactorPart_mul_smoothPart S hq.ne'
  rw [h0, zero_mul] at heq
  omega

theorem cofactorPart_le_self (S : Finset ℕ) (q : ℕ) : cofactorPart S q ≤ q :=
  Nat.div_le_self q _

theorem smoothPart_eq_self_of_primeFactors_subset {S : Finset ℕ} {q : ℕ}
    (hq : 0 < q) (hsub : q.primeFactors ⊆ S) : smoothPart S q = q := by
  unfold smoothPart
  have hsub' : q.primeFactors ⊆ S.filter Nat.Prime := fun p hp =>
    Finset.mem_filter.mpr ⟨hsub hp, Nat.prime_of_mem_primeFactors hp⟩
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hq.ne']
  symm
  apply Finset.prod_subset hsub'
  intro p _ hnot
  have hz : q.factorization p = 0 := by
    by_contra hne
    exact hnot (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
  simp [hz]

end CmPeriodsRidout.FinitePrimes
