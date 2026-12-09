import QuadraticPi.LemniscateTarget
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace CmPeriodsRidout

open QuadraticPi Set
open scoped Interval

/-- Legendre’s complete elliptic integral at the modulus 1/√2. -/
def ellipticKHalf : ℝ :=
  ∫ t in (0 : ℝ)..1, 1 / (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2 / 2))

/-- The real period after scaling the square lattice by 1/√2. -/
def scaledLemniscatePeriod : ℝ := Lemniscate.Omega / Real.sqrt 2

/-- The monotone substitution s = √2 t / √(1 + t²) relates the two
integral definitions, including at the singular endpoint. -/
theorem ellipticKHalf_eq_scaledLemniscatePeriod :
    ellipticKHalf = scaledLemniscatePeriod := by
  let r := Real.sqrt 2
  let f (t : ℝ) := r * t / Real.sqrt (1 + t ^ 2)
  let df (t : ℝ) := r / Real.sqrt (1 + t ^ 2) ^ 3
  let g (t : ℝ) := 1 / (Real.sqrt (1 - t ^ 2) * Real.sqrt (1 - t ^ 2 / 2))
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrad (t : ℝ) : 0 < 1 + t ^ 2 := by positivity
  have hd (t : ℝ) : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (hrad t)
  have hderiv (t : ℝ) : HasDerivAt f (df t) t := by
    have hnum : HasDerivAt (fun y : ℝ => r * y) r t := by
      simpa using (hasDerivAt_id t).const_mul r
    have hrad' : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_id t).fun_pow 2).const_add (1 : ℝ)
    have hden := hrad'.sqrt (hrad t).ne'
    have hh := hnum.fun_div hden (hd t).ne'
    let D := Real.sqrt (1 + t ^ 2)
    have hD : 0 < D := hd t
    have hD2 : D ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (hrad t).le
    have hcoef : (r * D - r * t * (2 * t / (2 * D))) / D ^ 2 = r / D ^ 3 := by
      calc
        _ = r * (D ^ 2 - t ^ 2) / D ^ 3 := by field_simp [hD.ne']
        _ = _ := by rw [hD2, add_sub_cancel_right, mul_one]
    change HasDerivAt f ((r * D - r * t * (2 * t / (2 * D))) / D ^ 2) t at hh
    rw [hcoef] at hh
    exact hh
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun t => (hderiv t).continuousAt)
  have hchange := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (a := (0 : ℝ)) (b := 1)
    (f := f) (f' := df) (g := g) hf.continuousOn (fun t _ => hderiv t)
    (fun t _ => div_nonneg hr.le (pow_nonneg (hd t).le _))
  have h0 : f 0 = 0 := by simp [f]
  have h1 : f 1 = 1 := by
    dsimp only [f]
    rw [mul_one, one_pow, show (1 : ℝ) + 1 = 2 by norm_num]
    exact div_self hr.ne'
  rw [h0, h1] at hchange
  have hpoint : EqOn (fun t => (g ∘ f) t * df t)
      (fun t => r * (1 / Real.sqrt (1 - t ^ 4))) (uIcc (0 : ℝ) 1) := by
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    let D := Real.sqrt (1 + t ^ 2)
    let E := Real.sqrt (1 - t ^ 2)
    have hD : 0 < D := hd t
    have hD2 : D ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (hrad t).le
    have ht2 : 0 ≤ 1 - t ^ 2 := by
      exact sub_nonneg.mpr (pow_le_one₀ ht'.1 ht'.2)
    have hf2 : f t ^ 2 = 2 * t ^ 2 / (1 + t ^ 2) := by
      change (r * t / D) ^ 2 = _
      rw [div_pow, mul_pow, hr2, hD2]
    have hfa : 1 - f t ^ 2 = (1 - t ^ 2) / (1 + t ^ 2) := by
      rw [hf2]
      field_simp [(hrad t).ne']
      ring
    have hfb : 1 - f t ^ 2 / 2 = 1 / (1 + t ^ 2) := by
      rw [hf2]
      field_simp [(hrad t).ne']
      ring
    have hsqrt : Real.sqrt (1 - t ^ 4) = E * D := by
      rw [show 1 - t ^ 4 = (1 - t ^ 2) * (1 + t ^ 2) by ring, Real.sqrt_mul ht2]
    change 1 / (Real.sqrt (1 - f t ^ 2) * Real.sqrt (1 - f t ^ 2 / 2)) * (r / D ^ 3) =
      r * (1 / Real.sqrt (1 - t ^ 4))
    rw [hfa, hfb, Real.sqrt_div ht2, Real.sqrt_div zero_le_one, Real.sqrt_one, hsqrt]
    change 1 / ((E / D) * (1 / D)) * (r / D ^ 3) = r * (1 / (E * D))
    by_cases hE : E = 0
    · simp [hE]
    · field_simp [hE, hD.ne']
  have hcoeff : 2 / r = r := (div_eq_iff hr.ne').2 (by simpa [pow_two] using hr2.symm)
  unfold ellipticKHalf scaledLemniscatePeriod Lemniscate.Omega Lemniscate.integrand
  change (∫ t in (0 : ℝ)..1, g t) = (2 * (∫ t in (0 : ℝ)..1, 1 / Real.sqrt (1 - t ^ 4))) / r
  rw [← hchange, intervalIntegral.integral_congr hpoint, intervalIntegral.integral_const_mul]
  rw [mul_comm (2 : ℝ), mul_div_assoc, hcoeff, mul_comm]

end CmPeriodsRidout
