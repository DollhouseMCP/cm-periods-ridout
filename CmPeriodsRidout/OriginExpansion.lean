import CmPeriodsRidout.Binomial
import CmPeriodsRidout.Determinant

noncomputable section
namespace CmPeriodsRidout

open Polynomial
open scoped BigOperators

/-- The contribution of one tag to the valuation of a determinant term. -/
def exponent {m : ℕ} (n β τ : Fin m → ℕ) : ℕ := ∑ i, n i * (τ i - β i)

def logCoeff {m : ℕ} {R : Type*} [CommRing R] (P : Polynomial R)
    (G : Fin m → Polynomial R) (s : ℕ) (β τ : Fin m → ℕ) : R :=
  (P * ∏ i, C ((τ i).choose (β i) : R) * G i ^ (τ i - β i)).coeff s

def centerCoeff {m : ℕ} {R : Type*} [CommRing R] (z : Fin m → R)
    (β τ : Fin m → ℕ) : R :=
  ∏ i, ((τ i).choose (β i) : R) * z i ^ (τ i - β i)

theorem logCoeff_eq_zero {m : ℕ} {R : Type*} [CommRing R] (P : Polynomial R)
    (G : Fin m → Polynomial R) (s : ℕ) (β τ : Fin m → ℕ) (h : ¬ ∀ i, β i ≤ τ i) :
    logCoeff P G s β τ = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  unfold logCoeff
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])]
  simp

theorem centerCoeff_eq_zero {m : ℕ} {R : Type*} [CommRing R] (z : Fin m → R)
    (β τ : Fin m → ℕ) (h : ¬ ∀ i, β i ≤ τ i) :
    centerCoeff z β τ = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.choose_eq_zero_of_lt hi])

private theorem logCoeff_scale {m : ℕ} {R : Type*} [CommRing R] (P : Polynomial R)
    (G : Fin m → Polynomial R) (base : R) (s : ℕ) (n β τ : Fin m → ℕ) :
    logCoeff P (fun i => C (base ^ n i) * G i) s β τ =
      base ^ exponent n β τ * logCoeff P G s β τ := by
  have hfac (i : Fin m) : C ((τ i).choose (β i) : R) *
      (C (base ^ n i) * G i) ^ (τ i - β i) =
      C (base ^ (n i * (τ i - β i))) * (C ((τ i).choose (β i) : R) * G i ^ (τ i - β i)) := by
    rw [mul_pow, ← map_pow, ← pow_mul]
    ring
  simp only [logCoeff, hfac, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  rw [mul_left_comm, coeff_C_mul]
  rfl

private theorem centerCoeff_scale {m : ℕ} {R : Type*} [CommRing R] (z : Fin m → R)
    (base : R) (n β τ : Fin m → ℕ) :
    centerCoeff (fun i => base ^ n i * z i) β τ =
      base ^ exponent n β τ * centerCoeff z β τ := by
  have hfac (i : Fin m) : ((τ i).choose (β i) : R) * (base ^ n i * z i) ^ (τ i - β i) =
      base ^ (n i * (τ i - β i)) * (((τ i).choose (β i) : R) * z i ^ (τ i - β i)) := by
    rw [mul_pow, ← pow_mul]
    ring
  simp only [centerCoeff, exponent, hfac, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Select log factors in the exact cleared entry to extract denominator powers. -/
theorem clearedEntry_denominator {m : ℕ} {R : Type*} [CommRing R]
    (P : Polynomial R) (G : Fin m → Polynomial R) (z : Fin m → R)
    (base : R) (s : ℕ) (n β α : Fin m → ℕ) :
    clearedEntry P (fun i => C (z i)) (fun i => C (base ^ n i) * G i) s β α =
      ∑ τ : (∀ i, Fin (α i + 1)),
        (base ^ exponent n β (fun i => τ i) * logCoeff P G s β (fun i => τ i)) *
          centerCoeff z (fun i => τ i) α := by
  rw [clearedEntry_split]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [← map_pow, ← map_mul, ← map_prod]
  rw [mul_comm _ (C _), coeff_C_mul]
  rw [← logCoeff_scale]
  exact mul_comm _ _

/-- Select center factors in the same entry to extract numerator powers. -/
theorem clearedEntry_numerator {m : ℕ} {R : Type*} [CommRing R]
    (P : Polynomial R) (G : Fin m → Polynomial R) (z : Fin m → R)
    (base : R) (s : ℕ) (n β α : Fin m → ℕ) :
    clearedEntry P (fun i => C (base ^ n i * z i)) G s β α =
      ∑ τ : (∀ i, Fin (α i + 1)),
        (base ^ exponent n β (fun i => τ i) * centerCoeff z β (fun i => τ i)) *
          logCoeff P G s (fun i => τ i) α := by
  have hswap : clearedEntry P (fun i => C (base ^ n i * z i)) G s β α =
      clearedEntry P G (fun i => C (base ^ n i * z i)) s β α := by
    simp_rw [clearedEntry, add_comm (C _)]
  rw [hswap, clearedEntry_split]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [← map_pow, ← map_mul, ← map_prod]
  rw [mul_comm P (C _), mul_assoc, coeff_C_mul]
  rw [← centerCoeff_scale]
  rfl

end CmPeriodsRidout
