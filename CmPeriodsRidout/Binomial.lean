-- Binomial identity adapted from the Apache-2.0 lemniscate-partly-smooth proof.
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Sum

noncomputable section

namespace CmPeriodsRidout

open scoped BigOperators

private theorem binomial_clearing {R : Type*} [CommRing R]
    (L z G : R) (h α β : ℕ) (hα : α ≤ h) :
    L ^ h * (α.choose β : R) * (z + G) ^ (α - β) =
      ∑ τ : Fin (α + 1), L ^ (h - τ) * (α.choose τ : R) * z ^ (α - τ) *
        (L ^ β * ((τ : ℕ).choose β : R) * (L * G) ^ ((τ : ℕ) - β)) := by
  classical
  by_cases hβ : β ≤ α
  · rw [add_comm z G, add_pow, Finset.mul_sum]
    let f (τ : ℕ) : R := L ^ (h - τ) * (α.choose τ : R) * z ^ (α - τ) *
      (L ^ β * (τ.choose β : R) * (L * G) ^ (τ - β))
    change (∑ k ∈ Finset.range (α - β + 1),
      L ^ h * (α.choose β : R) * (G ^ k * z ^ (α - β - k) * ((α - β).choose k : R))) =
      ∑ τ : Fin (α + 1), f τ
    rw [Fin.sum_univ_eq_sum_range]
    calc
      _ = ∑ τ ∈ Finset.Icc β α, f τ := by
        apply Finset.sum_bij (fun k _ => β + k)
        · intro k hk
          simp only [Finset.mem_range] at hk
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro x _ y _ hxy
          exact Nat.add_left_cancel hxy
        · intro τ hτ
          rw [Finset.mem_Icc] at hτ
          exact ⟨τ - β, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k hk
          have hkα := Finset.mem_range.mp hk
          have hchoose := congrArg (fun j : ℕ => (j : R))
            (Nat.choose_mul (n := α) (k := β + k) (s := β) (by omega))
          push_cast at hchoose
          rw [show β + k - β = k by omega] at hchoose
          dsimp only [f]
          have hL : L ^ h = L ^ (h - (β + k)) * L ^ β * L ^ k := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
          rw [show α - (β + k) = α - β - k by omega,
            show β + k - β = k by omega, mul_pow, hL]
          linear_combination
            (L ^ (h - (β + k)) * L ^ β * L ^ k * G ^ k * z ^ (α - β - k)) * (-hchoose)
      _ = _ := Finset.sum_subset (fun τ hτ => Finset.mem_range.mpr (by
        have := (Finset.mem_Icc.mp hτ).2
        omega)) (fun τ hτ hnot => by
          have hτα := Finset.mem_range.mp hτ
          have htβ : τ < β := by
            rw [Finset.mem_Icc] at hnot
            omega
          simp [f, Nat.choose_eq_zero_of_lt htβ])
  · have hlt : α < β := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro τ _
    have htβ : (τ : ℕ) < β := by have := τ.isLt; omega
    simp [Nat.choose_eq_zero_of_lt htβ]
/-- The two binomial choices, expressed using the degree between the row
and column degrees. Commuting the two inputs exchanges the choices. -/
private theorem split_binomial {R : Type*} [CommRing R] (z g : R) (α β : ℕ) :
    (α.choose β : R) * (z + g) ^ (α - β) =
      ∑ τ : Fin (α + 1), ((τ.val.choose β : R) * g ^ (τ.val - β)) *
        ((α.choose τ.val : R) * z ^ (α - τ.val)) := by
  have h := binomial_clearing (1 : R) z g α α β le_rfl
  simp only [one_pow, one_mul] at h
  rw [h]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

open Polynomial in
/-- The exact cleared entry over an arbitrary coefficient ring. -/
def clearedEntry {R : Type*} [CommRing R] {m : ℕ}
    (P : Polynomial R) (z G : Fin m → Polynomial R)
    (s : ℕ) (β α : Fin m → ℕ) : R :=
  (P * ∏ i, C ((α i).choose (β i) : R) * (z i + G i) ^ (α i - β i)).coeff s

open Polynomial in
theorem clearedEntry_split {R : Type*} [CommRing R] {m : ℕ}
    (P : Polynomial R) (z G : Fin m → Polynomial R)
    (s : ℕ) (β α : Fin m → ℕ) :
    clearedEntry P z G s β α =
      ∑ τ : (∀ i, Fin (α i + 1)), (P *
        (∏ i, C (((τ i).val.choose (β i) : ℕ) : R) * G i ^ ((τ i).val - β i)) *
        ∏ i, C (((α i).choose (τ i).val : ℕ) : R) * z i ^ (α i - (τ i).val)).coeff s := by
  classical
  unfold clearedEntry
  have hbin (i : Fin m) := split_binomial (z i) (G i) (α i) (β i)
  simp only [C_eq_natCast] at *
  simp_rw [hbin, Fintype.prod_sum, Finset.mul_sum, finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.prod_mul_distrib, mul_assoc]

end CmPeriodsRidout
