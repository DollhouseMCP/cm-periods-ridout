import CmPeriodsRidout.Bounds

noncomputable section
namespace CmPeriodsRidout

open FinitePrimes

private theorem ridout_of_int_div {x : ℝ} (hx : RidoutBound x)
    (a : ℤ) (ha : a ≠ 0) (b : ℕ) (hb : b ≠ 0) :
    RidoutBound ((a : ℝ) / b * x) := by
  intro S ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨Q, hQ, hbound⟩ := hx S (ε / 2) hε2
  let A := a.natAbs
  let c := (A : ℝ) / b
  have hA : 0 < A := Int.natAbs_pos.mpr ha
  have hAR : 0 < (A : ℝ) := by exact_mod_cast hA
  have hbR : 0 < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hc : 0 < c := div_pos hAR hbR
  let D := c * (A : ℝ) ^ (-(2 + ε / 2))
  have hD : 0 < D := mul_pos hc (Real.rpow_pos_of_pos hAR _)
  obtain ⟨Q₁, hsmall⟩ := eventually_small_negative_power hε2 hD
  refine ⟨max Q Q₁, hQ.trans (le_max_left _ _), fun p q hq hp => ?_⟩
  let k := a.sign * (b : ℤ)
  have hsign : a.sign.natAbs = 1 := Int.natAbs_sign_of_ne_zero ha
  have hk : k.natAbs = b := by simp [k, Int.natAbs_mul, hsign]
  have hk0 : k ≠ 0 := fun h => hb (by simpa [h] using hk.symm)
  have hqQ : Q ≤ q := (le_max_left _ _).trans hq
  have hq2 : 2 ≤ q := hQ.trans hqQ
  have hq0 : 0 < q := zero_lt_two.trans_le hq2
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hq' : Q ≤ A * q := hqQ.trans (Nat.le_mul_of_pos_left q hA)
  have hl := hbound (k * p) (A * q) hq' (mul_ne_zero hk0 hp)
  have hkp : (k * p).natAbs = b * p.natAbs := by rw [Int.natAbs_mul, hk]
  have hcAbs : |(a : ℝ) / b| = c := by
    rw [abs_div, abs_of_pos hbR, ← Int.cast_abs, ← Nat.cast_natAbs]
  have hka : (a : ℝ) / b * (k : ℝ) = A := by
    have hs : (a : ℝ) * (a.sign : ℝ) = (A : ℝ) := by
      rw [mul_comm, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast]
    simp only [k, Int.cast_mul, Int.cast_natCast]
    calc
      _ = (a : ℝ) * (a.sign : ℝ) * ((b : ℝ) / b) := by ring
      _ = _ := by rw [div_self hbR.ne', mul_one, hs]
  have hratio : (a : ℝ) / b * ((k * p : ℤ) : ℝ) / (A * q : ℕ) = (p : ℝ) / q := by
    rw [Int.cast_mul, ← mul_assoc, hka, Nat.cast_mul, mul_div_mul_left _ _ hAR.ne']
  have herr : |(a : ℝ) / b * x - (p : ℝ) / q| =
      c * |x - ((k * p : ℤ) : ℝ) / (A * q : ℕ)| := by
    rw [← hcAbs, ← abs_mul, mul_sub, ← mul_div_assoc, hratio]
  rw [herr]
  apply lt_trans _ (mul_lt_mul_of_pos_left hl hc)
  rw [hkp, smoothPart_mul _ hb (by simpa using hp), smoothPart_mul _ hA.ne' hq0.ne',
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.mul_rpow hAR.le hqR.le]
  have hs (n : ℕ) : (1 : ℝ) ≤ smoothPart S n := by exact_mod_cast smoothPart_pos S n
  have hre : (q : ℝ) ^ (-(2 + ε)) =
      (q : ℝ) ^ (-(ε / 2)) * (q : ℝ) ^ (-(2 + ε / 2)) := by
    rw [← Real.rpow_add hqR]
    congr 1
    ring
  rw [hre]
  calc
    _ < D * ((smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) *
          (q : ℝ) ^ (-(2 + ε / 2))) := by
      rw [show (smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ) *
          ((q : ℝ) ^ (-(ε / 2)) * (q : ℝ) ^ (-(2 + ε / 2))) =
        (q : ℝ) ^ (-(ε / 2)) * ((smoothPart S p.natAbs : ℝ) *
          (smoothPart S q : ℝ) * (q : ℝ) ^ (-(2 + ε / 2))) by ring]
      have hpS : 0 < (smoothPart S p.natAbs : ℝ) := by exact_mod_cast smoothPart_pos S p.natAbs
      have hqS : 0 < (smoothPart S q : ℝ) := by exact_mod_cast smoothPart_pos S q
      exact mul_lt_mul_of_pos_right (hsmall q ((le_max_right _ _).trans hq))
        (mul_pos (mul_pos hpS hqS) (Real.rpow_pos_of_pos hqR _))
    _ ≤ c * (((smoothPart S b : ℝ) * (smoothPart S p.natAbs : ℝ)) *
        ((smoothPart S A : ℝ) * (smoothPart S q : ℝ)) *
        ((A : ℝ) ^ (-(2 + ε / 2)) * (q : ℝ) ^ (-(2 + ε / 2)))) := by
      dsimp only [D]
      calc
        _ = c * (((smoothPart S p.natAbs : ℝ) * (smoothPart S q : ℝ)) *
            ((A : ℝ) ^ (-(2 + ε / 2)) * (q : ℝ) ^ (-(2 + ε / 2)))) := by ring
        _ ≤ _ := by
          have hp' := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (smoothPart S p.natAbs)) (hs b)
          have hq' := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (smoothPart S q)) (hs A)
          gcongr

theorem RidoutBound.rat_mul {x : ℝ} (h : RidoutBound x) (r : ℚ) (hr : r ≠ 0) :
    RidoutBound ((r : ℝ) * x) := by
  have hnum : r.num ≠ 0 := by simpa using hr
  rw [Rat.cast_def]
  exact ridout_of_int_div h r.num hnum r.den r.den_ne_zero

end CmPeriodsRidout
