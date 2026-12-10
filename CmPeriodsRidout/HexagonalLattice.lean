import CmPeriodsRidout.Pilots
import CmPeriodsRidout.ThetaSimplicity
import QuadraticPi.LemniscateOmegaNormalization
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Order.Interval.Finset.Box

noncomputable section
namespace CmPeriodsRidout

open Complex QuadraticPi EllipticLatticeScale EllipticLatticeTheta
open EllipticCMAction LemniscateSquareLattice FinitePrimes
open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate Topology

local notation "ρ" => eisensteinRoot

private theorem sqrt_three_sq : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private theorem rho_re : (ρ : ℂ).re = -1 / 2 := by
  norm_num [eisensteinRoot, Complex.div_re, Complex.normSq_apply]

private theorem rho_im : (ρ : ℂ).im = Real.sqrt 3 / 2 := by
  norm_num [eisensteinRoot, Complex.div_im, Complex.normSq_apply]

private theorem rho_im_pos : 0 < (ρ : ℂ).im := by
  rw [rho_im]
  positivity

private theorem rho_quadratic : ρ ^ 2 + ρ + 1 = 0 := by
  apply Complex.ext
  · simp only [pow_two, add_re, mul_re, rho_re, rho_im, one_re, zero_re]
    nlinarith [sqrt_three_sq]
  · simp only [pow_two, add_im, mul_im, rho_re, rho_im, one_im, zero_im]
    ring

private theorem rho_cube : ρ ^ 3 = 1 := by
  linear_combination (ρ - 1) * rho_quadratic

private theorem rho_ne_one : ρ ≠ 1 := by
  intro h
  simpa [h] using rho_im_pos

private theorem conj_rho : conj ρ = -1 - ρ := by
  apply Complex.ext
  · norm_num [rho_re]
  · simp

private def hexUnitPair : PeriodPair where
  ω₁ := 1
  ω₂ := ρ
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro a b h
    have hb : b * (ρ : ℂ).im = 0 := by simpa using congrArg Complex.im h
    have hzero := (mul_eq_zero.mp hb).resolve_right rho_im_pos.ne'
    exact ⟨by simpa [hzero] using congrArg Complex.re h, hzero⟩

private def hexCoord (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * ρ

private def rhoAction : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (-p.2, p.1 - p.2)
  invFun p := (p.2 - p.1, -p.1)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by ext <;> dsimp <;> omega

private theorem hexCoord_rho (p : ℤ × ℤ) :
    hexCoord (rhoAction p) = ρ * hexCoord p := by
  simp only [rhoAction, Equiv.coe_fn_mk, hexCoord, Int.cast_neg, Int.cast_sub]
  linear_combination -(p.2 : ℂ) * rho_quadratic

private theorem hexUnitPair_cm : PreservesLattice hexUnitPair ρ := by
  intro z hz
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
  refine PeriodPair.mem_lattice.mpr ⟨-n, m - n, ?_⟩
  simpa [hexCoord, hexUnitPair, rhoAction] using hexCoord_rho (m, n)

private def unitConjAction : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun p := (p.1 - p.2, -p.2)
  invFun p := (p.1 - p.2, -p.2)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by ext <;> dsimp <;> omega

private theorem hexCoord_conj (p : ℤ × ℤ) :
    hexCoord (unitConjAction p) = conj (hexCoord p) := by
  simp [unitConjAction, hexCoord, conj_rho]
  ring

private theorem hexUnit_G (n : ℕ) :
    hexUnitPair.G n = ∑' p : ℤ × ℤ, (hexCoord p ^ n)⁻¹ := by
  simpa [hexCoord, hexUnitPair] using G_eq_tsum_pair hexUnitPair n

private theorem hexUnit_g₂ : hexUnitPair.g₂ = 0 := by
  have hpow : ρ ^ 4 = ρ := by
    linear_combination ρ * rho_cube
  have hscale : hexUnitPair.G 4 = ρ⁻¹ * hexUnitPair.G 4 := calc
    _ = ∑' p : ℤ × ℤ, (hexCoord (rhoAction p) ^ 4)⁻¹ := by
      rw [hexUnit_G]
      exact (rhoAction.tsum_eq (f := fun p => (hexCoord p ^ 4)⁻¹)).symm
    _ = _ := by
      rw [hexUnit_G, ← tsum_mul_left]
      apply tsum_congr
      intro p
      simp [hexCoord_rho, mul_pow, hpow, mul_inv_rev, mul_comm]
  have hr : ρ ≠ 0 := by
    intro h
    simpa [h] using rho_im_pos
  have he : (ρ - 1) * hexUnitPair.G 4 = 0 := by
    have h := congrArg (fun x : ℂ => ρ * x) hscale
    rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul] at h
    linear_combination h
  simp [PeriodPair.g₂, (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr rho_ne_one)]

private theorem hexUnit_g₃_real : (hexUnitPair.g₃.re : ℂ) = hexUnitPair.g₃ := by
  have h : conj (hexUnitPair.G 6) = hexUnitPair.G 6 := by
    rw [hexUnit_G, Complex.conj_tsum, ← unitConjAction.tsum_eq]
    simp [hexCoord_conj, map_inv₀, map_pow]
  apply Complex.conj_eq_iff_re.mp
  simp only [PeriodPair.g₃, map_mul, map_ofNat, h]

private def sexticTerm (p : ℤ × ℤ) : ℂ :=
  (hexCoord p ^ 6)⁻¹

private theorem summable_sexticTerm : Summable sexticTerm := by
  have hs := (hexUnitPair.hasSum_sumInvPow 0 (by norm_num : 2 < 6)).summable
  have ht := hs.comp_injective hexUnitPair.latticeEquivProd.symm.injective
  apply ht.congr
  intro p
  change ((((hexUnitPair.latticeEquivProd.symm p : hexUnitPair.lattice) : ℂ) - 0) ^ 6)⁻¹ = _
  rw [PeriodPair.latticeEquiv_symm_apply]
  simp [hexUnitPair, hexCoord, sexticTerm]

private theorem hexCoord_norm_sq (p : ℤ × ℤ) :
    ‖hexCoord p‖ ^ 2 = (p.1 : ℝ) ^ 2 - (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, hexCoord, add_re, add_im, mul_re, mul_im,
    intCast_re, intCast_im, zero_mul, sub_zero, zero_add, add_zero, rho_re, rho_im]
  have h := congrArg (fun x : ℝ => (p.2 : ℝ) ^ 2 * x) sqrt_three_sq
  nlinarith only [h]

private def eisensteinUnits : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}

private theorem sexticTerm_of_unit (p : ℤ × ℤ) (hp : p ∈ eisensteinUnits) :
    sexticTerm p = 1 := by
  have h1 : (1 + ρ) ^ 3 = -1 := by
    linear_combination 3 * rho_quadratic + rho_cube
  have h2 : ρ ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, rho_cube, one_pow]
  have h3 : (1 + ρ) ^ 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, h1]
    norm_num
  simp only [eisensteinUnits, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [sexticTerm, hexCoord, h2, h3, neg_pow]
  rw [show -1 + -ρ = -(1 + ρ) by ring]
  rw [neg_pow, h3]
  norm_num

-- Bound the terms outside the six units by their absolute values.
private def sexticError (p : ℤ × ℤ) : ℝ :=
  if p ∈ eisensteinUnits then 0 else ‖sexticTerm p‖

private theorem sexticError_nonneg (p : ℤ × ℤ) : 0 ≤ sexticError p := by
  dsimp [sexticError]
  split <;> positivity

private theorem sexticError_le (p : ℤ × ℤ) : sexticError p ≤ ‖sexticTerm p‖ := by
  dsimp [sexticError]
  split <;> simp

private theorem sum_sexticError_box_one : ∑ p ∈ (Finset.box 1 : Finset (ℤ × ℤ)),
    sexticError p = 2 / 27 := by
  have hbox : (Finset.box 1 : Finset (ℤ × ℤ)) =
      {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1), (1, -1), (-1, 1)} := by
    ext ⟨a, b⟩
    simp only [Int.mem_box, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have norm_formula (p : ℤ × ℤ) : ‖sexticTerm p‖ =
      (((p.1 : ℝ) ^ 2 - (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2) ^ 3)⁻¹ := by
    rw [sexticTerm, norm_inv, norm_pow, show (6 : ℕ) = 2 * 3 by decide, pow_mul,
      hexCoord_norm_sq]
  rw [hbox]
  norm_num [Finset.sum_insert, sexticError, eisensteinUnits, norm_formula]

private theorem hexCoord_norm_sq_ge (p : ℤ × ℤ) (k : ℕ)
    (hp : p ∈ (Finset.box k : Finset (ℤ × ℤ))) : 3 / 4 * (k : ℝ) ^ 2 ≤ ‖hexCoord p‖ ^ 2 := by
  have hk := Int.mem_box.mp hp
  rw [hexCoord_norm_sq]
  rcases le_total p.1.natAbs p.2.natAbs with h | h
  · rw [max_eq_right h] at hk
    have he : (k : ℝ) = |(p.2 : ℝ)| := by
      rw [← hk, Nat.cast_natAbs, Int.cast_abs]
    rw [he, sq_abs]
    nlinarith only [sq_nonneg ((p.1 : ℝ) - p.2 / 2)]
  · rw [max_eq_left h] at hk
    have he : (k : ℝ) = |(p.1 : ℝ)| := by
      rw [← hk, Nat.cast_natAbs, Int.cast_abs]
    rw [he, sq_abs]
    nlinarith only [sq_nonneg ((p.2 : ℝ) - p.1 / 2)]

-- On the shell of radius n + 1, the bound by (n + 1)⁻⁵ gives a telescoping bound.
private theorem sum_sexticError_box_succ (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (Finset.box (n + 1) : Finset (ℤ × ℤ)), sexticError p ≤
      (64 / 27 : ℝ) * (1 / n - 1 / (n + 1)) := by
  let k : ℝ := (n : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk2 : (2 : ℝ) ≤ k := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    dsimp [k]
    linarith
  have hprod : 8 * (n : ℝ) * k ≤ k ^ 5 := calc
    _ ≤ 8 * k * k := by gcongr; exact le_add_of_nonneg_right zero_le_one
    _ ≤ k ^ 3 * k * k := by
      have : (8 : ℝ) ≤ k ^ 3 := by
        calc
          8 = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) hk2 3
      gcongr
    _ = _ := by ring
  calc
    _ ≤ ∑ _p ∈ (Finset.box (n + 1) : Finset (ℤ × ℤ)), ((3 / 4 * k ^ 2) ^ 3)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      refine (sexticError_le p).trans ?_
      rw [sexticTerm, norm_inv, norm_pow, show (6 : ℕ) = 2 * 3 by decide, pow_mul]
      apply inv_anti₀ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      simpa only [k, Nat.cast_add, Nat.cast_one] using hexCoord_norm_sq_ge p (n + 1) hp
    _ = 8 * k * ((3 / 4 * k ^ 2) ^ 3)⁻¹ := by
      rw [Finset.sum_const, Int.card_box (by omega : n + 1 ≠ 0), nsmul_eq_mul]
      push_cast
      rfl
    _ = (512 / 27 : ℝ) / k ^ 5 := by field_simp; ring
    _ ≤ (64 / 27 : ℝ) / ((n : ℝ) * k) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [hprod]
    _ = _ := by dsimp [k]; field_simp; ring

private theorem sum_sexticError_square (n : ℕ) :
    ∑ p ∈ (Finset.Icc (-((n + 1 : ℕ) : ℤ × ℤ)) (n + 1 : ℕ)), sexticError p ≤
      2 / 27 + (64 / 27 : ℝ) * (1 - 1 / (n + 1)) := by
  induction n with
  | zero =>
    have h := Finset.box_succ_disjUnion (α := ℤ × ℤ) 0
    rw [← h, Finset.sum_disjUnion, sum_sexticError_box_one]
    have hz : sexticError (0 : ℤ × ℤ) = 0 := by
      simp [sexticError, sexticTerm, hexCoord]
    norm_num [hz]
  | succ n ih =>
    have h := Finset.box_succ_disjUnion (α := ℤ × ℤ) (n + 1)
    rw [← h, Finset.sum_disjUnion]
    have htail := sum_sexticError_box_succ (n + 1) (by omega)
    push_cast at htail ih ⊢
    linarith only [ih, htail]

private theorem tsum_sexticError_le : ∑' p, sexticError p ≤ 66 / 27 := by
  have hs : Summable sexticError :=
    summable_sexticTerm.norm.of_nonneg_of_le sexticError_nonneg sexticError_le
  apply Summable.tsum_le_of_sum_le hs
  intro u
  let n := u.sup (fun p => max p.1.natAbs p.2.natAbs)
  have hsub : u ⊆ Finset.Icc (-((n + 1 : ℕ) : ℤ × ℤ)) (n + 1 : ℕ) := by
    intro p hp
    have h : max p.1.natAbs p.2.natAbs ≤ n := Finset.le_sup
      (f := fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs) hp
    have hm := max_le_iff.mp h
    simp only [Finset.mem_Icc, Prod.le_def, Prod.fst_neg, Prod.snd_neg,
      Prod.fst_natCast, Prod.snd_natCast]
    omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => sexticError_nonneg p)).trans
    ((sum_sexticError_square n).trans ?_)
  have h : 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  linarith

private theorem hexUnit_g₃_pos : 0 < hexUnitPair.g₃.re := by
  have herr : Summable sexticError :=
    summable_sexticTerm.norm.of_nonneg_of_le sexticError_nonneg sexticError_le
  have hs := (Complex.hasSum_re summable_sexticTerm.hasSum).add herr.hasSum
  have hnonneg (p : ℤ × ℤ) : 0 ≤ (sexticTerm p).re + sexticError p := by
    by_cases hp : p ∈ eisensteinUnits
    · simp [sexticError, hp, sexticTerm_of_unit p hp]
    · have h := (abs_le.mp (Complex.abs_re_le_norm (sexticTerm p))).1
      simpa [sexticError, hp] using (show 0 ≤ (sexticTerm p).re + ‖sexticTerm p‖ by linarith)
  have hsum : ∑ p ∈ eisensteinUnits, ((sexticTerm p).re + sexticError p) = 6 := by
    rw [Finset.sum_congr rfl (fun p hp => show (sexticTerm p).re + sexticError p = (1 : ℝ) by
      simp [sexticError, hp, sexticTerm_of_unit p hp]), Finset.sum_const,
      show eisensteinUnits.card = 6 by decide]
    norm_num
  have hle := hs.summable.sum_le_tsum eisensteinUnits (fun p _ => hnonneg p)
  rw [hsum, hs.tsum_eq] at hle
  change 6 ≤ (∑' p : ℤ × ℤ, (hexCoord p ^ 6)⁻¹).re + ∑' p, sexticError p at hle
  rw [← hexUnit_G] at hle
  have hpos : 0 < (hexUnitPair.G 6).re := by linarith [tsum_sexticError_le]
  simpa [PeriodPair.g₃, Complex.mul_re] using mul_pos (by norm_num : (0 : ℝ) < 140) hpos

private def hexScale : ℝ := (hexUnitPair.g₃.re / 4) ^ ((1 : ℝ) / 6)

private theorem hexScale_pos : 0 < hexScale :=
  Real.rpow_pos_of_pos (by linarith [hexUnit_g₃_pos]) _

private theorem hexScale_sixth : hexScale ^ 6 = hexUnitPair.g₃.re / 4 := by
  have h : 0 ≤ hexUnitPair.g₃.re / 4 := by linarith [hexUnit_g₃_pos]
  rw [hexScale, ← Real.rpow_mul_natCast h]
  norm_num

private theorem hexScale_complex_ne_zero : I * (hexScale : ℂ) ≠ 0 :=
  mul_ne_zero I_ne_zero (by exact_mod_cast hexScale_pos.ne')

private def hexPair : PeriodPair :=
  scale hexUnitPair (I * (hexScale : ℂ)) hexScale_complex_ne_zero

private theorem hexPair_first : hexPair.ω₁ = I * (hexScale : ℂ) := by
  simp [hexPair, hexUnitPair]

private theorem hexPair_second : hexPair.ω₂ = I * (hexScale : ℂ) * ρ := rfl

private theorem hexPair_ratio : ratio hexPair = ρ := by
  rw [ratio, hexPair_first, hexPair_second, mul_comm (I * (hexScale : ℂ))]
  exact mul_div_cancel_right₀ _ hexScale_complex_ne_zero

private theorem hexPair_g₂ : hexPair.g₂ = 0 := by
  rw [hexPair, EllipticInvariantScale.g2_scale, hexUnit_g₂, zero_div]

private theorem hexPair_g₃ : hexPair.g₃ = -4 := by
  have hI : I ^ 6 = -1 := by norm_num [pow_succ, I_sq]
  apply (EllipticInvariantScale.g3_scale_eq_iff _ _ _ _).mpr
  rw [mul_pow, hI, ← Complex.ofReal_pow, hexScale_sixth]
  calc
    _ = (hexUnitPair.g₃.re : ℂ) := hexUnit_g₃_real.symm
    _ = _ := by push_cast; ring

private theorem hexPair_cm : PreservesLattice hexPair ρ :=
  (preservesLattice_scale_iff _ _ _ _).mpr hexUnitPair_cm

private def hexRealPeriod : ℝ := Real.sqrt 3 * hexScale

private theorem hexRealPeriod_pos : 0 < hexRealPeriod :=
  mul_pos (Real.sqrt_pos.mpr (by norm_num)) hexScale_pos

private theorem hexRealPeriod_mem : (hexRealPeriod : ℂ) ∈ hexPair.lattice := by
  refine PeriodPair.mem_lattice.mpr ⟨-1, -2, ?_⟩
  rw [hexPair_first, hexPair_second]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, hexRealPeriod, Complex.ofReal_mul,
    eisensteinRoot]
  linear_combination -(Real.sqrt 3 : ℂ) * (hexScale : ℂ) * I_sq

private def hexPairCoord (p : ℤ × ℤ) : ℂ :=
  (p.1 : ℂ) * hexPair.ω₁ + (p.2 : ℂ) * hexPair.ω₂

private theorem hexPairCoord_eq (p : ℤ × ℤ) :
    hexPairCoord p = I * (hexScale : ℂ) * hexCoord p := by
  rw [hexPairCoord, hexPair_first, hexPair_second, hexCoord]
  ring

private theorem hexReal_not_mem (t : ℝ) (ht : t ∈ Ioo 0 hexRealPeriod) :
    (t : ℂ) ∉ hexPair.lattice := by
  intro h
  obtain ⟨m, n, he⟩ := PeriodPair.mem_lattice.mp h
  change hexPairCoord (m, n) = (t : ℂ) at he
  rw [hexPairCoord_eq] at he
  have him : hexScale * ((m : ℝ) - n / 2) = 0 := by
    have hi := congrArg Complex.im he
    simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, hexCoord, add_re,
      add_im, intCast_re, intCast_im, rho_re] at hi
    linear_combination hi
  have hn : (n : ℝ) = 2 * m := by
    linarith [(mul_eq_zero.mp him).resolve_left hexScale_pos.ne']
  have hre : t = -(m : ℝ) * hexRealPeriod := by
    have hr := congrArg Complex.re he
    simp only [mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, hexCoord, add_re,
      add_im, intCast_re, intCast_im, rho_im] at hr
    rw [hn] at hr
    unfold hexRealPeriod
    linear_combination -hr
  have hm₀ : (m : ℝ) < 0 := by
    by_contra! hm
    exact (not_le_of_gt ht.1) (hre ▸ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm)
      hexRealPeriod_pos.le)
  have hm₁ : (-1 : ℝ) < m := by
    have h := (mul_lt_mul_iff_left₀ hexRealPeriod_pos).mp
      (by simpa only [one_mul, ← hre] using ht.2 :
        -(m : ℝ) * hexRealPeriod < 1 * hexRealPeriod)
    linarith
  have hm₀' : m < 0 := by exact_mod_cast hm₀
  have hm₁' : -1 < m := by exact_mod_cast hm₁
  omega

private def rotatedConjAction : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
  unitConjAction.trans (Equiv.neg _)

private theorem hexPairCoord_conj (p : ℤ × ℤ) :
    hexPairCoord (rotatedConjAction p) = conj (hexPairCoord p) := by
  have hneg (q : ℤ × ℤ) : hexCoord (-q) = -hexCoord q := by
    simp [hexCoord]
    ring
  simp [hexPairCoord_eq, rotatedConjAction, hneg, hexCoord_conj]

private theorem hexP_real (t : ℝ) :
    ((hexPair.weierstrassP (t : ℂ)).re : ℂ) = hexPair.weierstrassP (t : ℂ) := by
  apply Complex.conj_eq_iff_re.mp
  simp only [weierstrassP_eq_tsum_pair, Complex.conj_tsum]
  let f (p : ℤ × ℤ) : ℂ := 1 / ((t : ℂ) - hexPairCoord p) ^ 2 - 1 / hexPairCoord p ^ 2
  change (∑' p, conj (f p)) = ∑' p, f p
  calc
    _ = ∑' p, f (rotatedConjAction p) := by
      apply tsum_congr
      intro p
      simp [f, hexPairCoord_conj]
    _ = _ := rotatedConjAction.tsum_eq f

private theorem hexP'_real (t : ℝ) :
    ((hexPair.derivWeierstrassP (t : ℂ)).re : ℂ) = hexPair.derivWeierstrassP (t : ℂ) := by
  apply Complex.conj_eq_iff_re.mp
  simp only [derivWeierstrassP_eq_tsum_pair, map_neg, Complex.conj_tsum]
  congr 1
  let f (p : ℤ × ℤ) : ℂ := 2 / ((t : ℂ) - hexPairCoord p) ^ 3
  change (∑' p, conj (f p)) = ∑' p, f p
  calc
    _ = ∑' p, f (rotatedConjAction p) := by
      apply tsum_congr
      intro p
      simp [f, hexPairCoord_conj, map_ofNat]
    _ = _ := rotatedConjAction.tsum_eq f

private def hexP (t : ℝ) : ℝ :=
  (hexPair.weierstrassP (t : ℂ)).re

private def hexP' (t : ℝ) : ℝ :=
  (hexPair.derivWeierstrassP (t : ℂ)).re

private theorem hasDerivAt_hexP (t : ℝ) (ht : t ∈ Ioo 0 hexRealPeriod) :
    HasDerivAt hexP (hexP' t) t := by
  have h := (hexPair.analyticOnNhd_weierstrassP _ (hexReal_not_mem t ht)).differentiableAt.hasDerivAt
  rw [hexPair.deriv_weierstrassP] at h
  exact h.real_of_complex

private theorem hasDerivAt_hexP' (t : ℝ) (ht : t ∈ Ioo 0 hexRealPeriod) :
    HasDerivAt hexP' (6 * hexP t ^ 2) t := by
  have h := (LemniscateDifferential.hasDerivAt_derivWeierstrassP
    hexPair (t : ℂ) (hexReal_not_mem t ht)).real_of_complex
  rw [hexPair_g₂, zero_div, sub_zero, ← hexP_real] at h
  change HasDerivAt (fun u : ℝ => (hexPair.derivWeierstrassP (u : ℂ)).re) (6 * hexP t ^ 2) t
  simpa [hexP, ← Complex.ofReal_pow, ← Complex.ofReal_mul] using h

private theorem hexP_cubic (t : ℝ) (ht : t ∈ Ioo 0 hexRealPeriod) :
    hexP' t ^ 2 = 4 * hexP t ^ 3 + 4 := by
  have h := hexPair.derivWeierstrassP_sq (t : ℂ) (hexReal_not_mem t ht)
  rw [hexPair_g₂, hexPair_g₃, zero_mul, sub_zero, sub_neg_eq_add,
    ← hexP_real, ← hexP'_real] at h
  exact_mod_cast h

private theorem hexP'_half : hexP' (hexRealPeriod / 2) = 0 := by
  let z : ℂ := (hexRealPeriod : ℂ) / 2
  have h := hexPair.derivWeierstrassP_add_coe (-z) ⟨_, hexRealPeriod_mem⟩
  change hexPair.derivWeierstrassP (-z + (hexRealPeriod : ℂ)) =
    hexPair.derivWeierstrassP (-z) at h
  rw [show -z + (hexRealPeriod : ℂ) = z by dsimp [z]; ring, hexPair.derivWeierstrassP_neg] at h
  have hz := CharZero.eq_neg_self_iff.mp h
  simpa [z, hexP', Complex.ofReal_div] using congrArg Complex.re hz

private theorem hexP_half : hexP (hexRealPeriod / 2) = -1 := by
  have h := hexP_cubic (hexRealPeriod / 2) ⟨by linarith [hexRealPeriod_pos],
    by linarith [hexRealPeriod_pos]⟩
  rw [hexP'_half] at h
  apply (show Odd (3 : ℕ) by decide).pow_injective
  nlinarith only [h]

private theorem half_subset_real : Ioc 0 (hexRealPeriod / 2) ⊆ Ioo 0 hexRealPeriod := by
  intro t ht
  exact ⟨ht.1, by linarith [ht.2, hexRealPeriod_pos]⟩

private theorem hexP'_neg (t : ℝ) (ht : t ∈ Ioo 0 (hexRealPeriod / 2)) : hexP' t < 0 := by
  let b := hexRealPeriod / 2
  have hb : b ∈ Ioc 0 b := ⟨by dsimp [b]; linarith [hexRealPeriod_pos], le_rfl⟩
  have hmono : MonotoneOn hexP' (Ioc 0 b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
      (f' := fun u => 6 * hexP u ^ 2)
    · intro u hu
      exact (hasDerivAt_hexP' u (half_subset_real hu)).continuousAt.continuousWithinAt
    · intro u hu
      exact (hasDerivAt_hexP' u (half_subset_real (interior_subset hu))).hasDerivWithinAt
    · intro u _
      positivity
  have ht' : t ∈ Ioc 0 b := ⟨ht.1, ht.2.le⟩
  have hle := (hmono ht' hb ht.2.le).trans_eq hexP'_half
  refine lt_of_le_of_ne hle ?_
  intro hzero
  -- Equality would force the derivative to vanish on the interval up to the half-period.
  let u := (t + b) / 2
  have htb : t < b := ht.2
  have hu : u ∈ Ioo t b := ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
  have hconst (v : ℝ) (hv : v ∈ Ioo t b) : hexP' v = 0 := by
    have hv' : v ∈ Ioc 0 b := ⟨ht.1.trans hv.1, hv.2.le⟩
    exact le_antisymm ((hmono hv' hb hv.2.le).trans_eq hexP'_half)
      (hzero ▸ hmono ht' hv' hv.1.le)
  have hd₀ : HasDerivAt hexP' 0 u := by
    apply (hasDerivAt_const u (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact hconst v hv
  have hu' : u ∈ Ioo 0 hexRealPeriod :=
    half_subset_real ⟨ht.1.trans hu.1, hu.2.le⟩
  have hd := (hasDerivAt_hexP' u hu').unique hd₀
  have hX : hexP u = 0 := sq_eq_zero_iff.mp (by linarith only [hd])
  have hc := hexP_cubic u hu'
  rw [hconst u hu, hX] at hc
  norm_num at hc

private theorem hexRealPeriod_eq_omega3 : hexRealPeriod = omega3 := by
  let b := hexRealPeriod / 2
  have hb : 0 < b := by dsimp [b]; linarith [hexRealPeriod_pos]
  have hcont : ContinuousOn hexP (Ioc 0 b) := fun t ht =>
    (hasDerivAt_hexP t (half_subset_real ht)).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn hexP (Ioc 0 b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) hcont
    intro t ht
    rw [interior_Ioc] at ht
    rw [(hasDerivAt_hexP t (half_subset_real ⟨ht.1, ht.2.le⟩)).deriv]
    exact hexP'_neg t ht
  have himage : hexP '' Ioo 0 b = Ioi (-1) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hexP_half ▸ hanti ⟨ht.1, ht.2.le⟩ ⟨hb, le_rfl⟩ ht.2
    · intro hx
      have hpole : Tendsto hexP (𝓝[>] 0) atTop :=
        LemniscateRealBranch.real_weierstrassP_tendsto_atTop hexPair
      have hsample : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 b ∧ x < hexP t := by
        filter_upwards [Ioo_mem_nhdsGT hb, hpole.eventually (eventually_gt_atTop x)] with t ht hx'
        exact ⟨ht, hx'⟩
      obtain ⟨t, ht, htx⟩ := hsample.exists
      have hx' : x ∈ Icc (hexP b) (hexP t) := ⟨by rw [hexP_half]; exact hx.le, htx.le⟩
      obtain ⟨u, hu, hux⟩ := isPreconnected_Ioc.intermediate_value
        (show b ∈ Ioc 0 b from ⟨hb, le_rfl⟩) ⟨ht.1, ht.2.le⟩ hcont hx'
      refine ⟨u, ⟨hu.1, lt_of_le_of_ne hu.2 ?_⟩, hux⟩
      intro he
      rw [he, hexP_half] at hux
      exact hx.ne' hux.symm
  have hintegrand (t : ℝ) (ht : t ∈ Ioo 0 b) :
      (-hexP' t) • (1 / Real.sqrt (hexP t ^ 3 + 1)) = (2 : ℝ) := by
    have hY := hexP'_neg t ht
    have hc := hexP_cubic t (half_subset_real ⟨ht.1, ht.2.le⟩)
    have hroot : Real.sqrt (hexP t ^ 3 + 1) = -hexP' t / 2 := by
      rw [show hexP t ^ 3 + 1 = (-hexP' t / 2) ^ 2 by nlinarith only [hc],
        Real.sqrt_sq (by linarith)]
    rw [smul_eq_mul, hroot]
    field_simp [hY.ne]
  have hchange := integral_image_eq_integral_deriv_smul_of_antitoneOn
    (f := hexP) (f' := hexP') (s := Ioo 0 b) measurableSet_Ioo
    (fun t ht => (hasDerivAt_hexP t (half_subset_real ⟨ht.1, ht.2.le⟩)).hasDerivWithinAt)
    (hanti.antitoneOn.mono Ioo_subset_Ioc_self) (fun x => 1 / Real.sqrt (x ^ 3 + 1))
  rw [himage, ← omega3, setIntegral_congr_fun measurableSet_Ioo hintegrand,
    setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)] at hchange
  simp only [sub_zero, smul_eq_mul, b] at hchange
  linarith

/-- The equianharmonic period is positive. -/
theorem omega3_pos : 0 < omega3 :=
  hexRealPeriod_eq_omega3 ▸ hexRealPeriod_pos

/-- Two-sided finite-prime bounds and exponent two for the real period of
the canonical differential on `y² = x³ + 1`. -/
theorem omega3_ridout_unconditional :
    irrationalityExponent omega3 = 2 ∧
      ReducedRidoutBound omega3 ∧ RidoutBound omega3 ∧ SUnitRidoutBound omega3 ∧
      (∀ b : ℕ, 2 ≤ b → FixedBaseLowerBound omega3 b ∧ fixedBaseExponent omega3 b = 1) := by
  have hL : 0 < (ratio hexPair).im := by rw [hexPair_ratio]; exact rho_im_pos
  have hsimple : deriv (multiplier hexPair) 0 ≠ 0 := by
    apply multiplier_simple_of_half_le hexPair
    rw [hexPair_ratio, rho_im]
    nlinarith [sqrt_three_sq, Real.sqrt_nonneg 3]
  have hperiod : (omega3 : ℂ) ∈ hexPair.lattice :=
    hexRealPeriod_eq_omega3 ▸ hexRealPeriod_mem
  have hm := EllipticCMExponentConclusion.cm_integral_period_main hexPair hL 0 1
    (by simpa using hexPair_g₂) (by simpa using hexPair_g₃) hsimple (by norm_num)
    ρ rho_im_pos.ne' hexPair_cm omega3 omega3_pos.ne' hperiod
  exact ⟨hm.2.1, omega3_ridout hexPair hL hexPair_g₂ hexPair_g₃ hexPair_cm
    hsimple omega3_pos.ne' hperiod⟩

end CmPeriodsRidout
