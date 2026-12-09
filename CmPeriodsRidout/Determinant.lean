-- Adapted from ArctanPartlySmooth/Determinant.lean and MuBLog (Apache-2.0).
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace CmPeriodsRidout

open scoped BigOperators

/-- In the row expansion, repeated labels and zero row coefficients contribute
zero. Every remaining term carries the stipulated total power of the chosen base. -/
theorem supported_power_dvd_det {R I J : Type*} [CommRing R]
    [Fintype I] [DecidableEq I] [Fintype J]
    (base : R) (L : ℕ) (e : I → J → ℕ) (c : I → J → R) (v : J → I → R)
    (hL : ∀ f : I → J, Function.Injective f → (∀ i, c i (f i) ≠ 0) →
      L ≤ ∑ i, e i (f i)) :
    base ^ L ∣ Matrix.det (fun i => ∑ j, (base ^ e i j * c i j) • v j) := by
  classical
  let D := (Matrix.detRowAlternating : (I → R) [⋀^I]→ₗ[R] R)
  change base ^ L ∣ D.toMultilinearMap (fun i => ∑ j, (base ^ e i j * c i j) • v j)
  rw [D.toMultilinearMap.map_sum]
  refine Finset.dvd_sum (fun f _ => ?_)
  change base ^ L ∣ D (fun i => (base ^ e i (f i) * c i (f i)) • v (f i))
  rw [D.map_smul_univ, smul_eq_mul]
  by_cases hc : ∀ i, c i (f i) ≠ 0
  swap
  · push Not at hc
    obtain ⟨i, hi⟩ := hc
    have hz : (∏ j, base ^ e j (f j) * c j (f j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [hz]
  by_cases hf : Function.Injective f
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow base (hL f hf hc)) _) _
  · obtain ⟨i, k, hik, hne⟩ := Function.not_injective_iff.mp hf
    have H : D (fun i => v (f i)) = 0 :=
      D.map_eq_zero_of_eq _ (congrArg v hik) hne
    simp [H]

end CmPeriodsRidout
