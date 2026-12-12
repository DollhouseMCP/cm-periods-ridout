import CmPeriodsRidout.LatticeJ
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import QuadraticPi.EllipticLatticeTheta

/-!
# Part B. Every complex number is the j-invariant of a lattice

A missing value would give a holomorphic reciprocal of weight −12, bounded
at infinity because the denominator has constant term one. Then identify
the modular quotient with the invariant of the ordered pair (1, τ).
-/

noncomputable section
namespace CmPeriodsRidout.CurveBridge

open UpperHalfPlane ModularForm SlashInvariantForm SlashInvariantFormClass
  OnePoint Filter EisensteinSeries QuadraticPi.EllipticLatticeTheta
open scoped MatrixGroups Topology Real

local notation "Δ" => ModularForm.discriminant

/-- A positive-weight level-one form with limit one has a zero in ℍ.
Otherwise its reciprocal is a modular form of negative weight. -/
private theorem exists_zero_of_tendsto_one {k : ℤ} (hk : 0 < k)
    (f : ModularForm 𝒮ℒ k) (hf : Tendsto (⇑f) atImInfty (𝓝 1)) :
    ∃ z : ℍ, f z = 0 := by
  by_contra! hn
  let u : ModularForm 𝒮ℒ 0 := ModularForm.const 1
  have hslash (γ : SL(2, ℤ)) : (⇑u / ⇑f) ∣[0 - k] γ = ⇑u / ⇑f := by
    have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
    simp_rw [div_slash_SL2, SL_slash, slash_action_eqn _ _ hγ]
  have hlim : Tendsto (⇑u / ⇑f) atImInfty (𝓝 ((1 : ℂ) / 1)) :=
    (show Tendsto (⇑u) atImInfty (𝓝 1) from tendsto_const_nhds).div hf one_ne_zero
  let g : ModularForm 𝒮ℒ (0 - k) :=
    { toFun := ⇑u / ⇑f
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ hslash γ
      holo' := u.holo'.div f.holo' hn
      bdd_at_cusps' {c} hc := by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [hslash, IsBoundedAtImInfty, BoundedAtFilter]
        exact hlim.isBigO_one ℝ }
  have hz := congrFun (ModularFormClass.levelOne_neg_weight_eq_zero (sub_neg.mpr hk) g)
    UpperHalfPlane.I
  exact div_ne_zero one_ne_zero (hn UpperHalfPlane.I) hz

/-- The level-one modular quotient attains every finite value. -/
theorem exists_modular_j (j₀ : ℂ) : ∃ z : ℍ, E₄ z ^ 3 / Δ z = j₀ := by
  let F : ModularForm 𝒮ℒ 12 := ModularForm.mcast (by decide) (E₄.pow 3)
  let f := F - j₀ • (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  have hval (z : ℍ) : f z = E₄ z ^ 3 - j₀ * Δ z := by
    change F z - j₀ * Δ z = _
    simp only [F, coe_mcast, coe_pow, Pi.pow_apply]
  have hfour : Tendsto (⇑E₄) atImInfty (𝓝 1) := tendsto_E_atImInfty (k := 4)
  have hΔ : Tendsto Δ atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have hf : Tendsto (⇑f) atImInfty (𝓝 1) := by
    have hj : Tendsto (fun _ : ℍ => j₀) atImInfty (𝓝 j₀) := tendsto_const_nhds
    rw [funext hval]
    simpa only [one_pow, mul_zero, sub_zero] using
      (hfour.pow 3).sub (hj.mul hΔ)
  obtain ⟨z, hz⟩ := exists_zero_of_tendsto_one (by decide : (0 : ℤ) < 12) f hf
  rw [hval] at hz
  exact ⟨z, (div_eq_iff (discriminant_ne_zero z)).mpr (sub_eq_zero.mp hz)⟩

private def standardPair (z : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := z
  indep := by
    apply LinearIndependent.pair_iff.mpr
    intro a b h
    have hb : b * (z : ℂ).im = 0 := by simpa using congrArg Complex.im h
    have hzero := (mul_eq_zero.mp hb).resolve_right z.im_pos.ne'
    exact ⟨by simpa [hzero] using congrArg Complex.re h, hzero⟩

/-- In the Eisenstein summand the first coordinate multiplies z, whereas
in the lattice coordinates the first coordinate multiplies 1. -/
private theorem standardPair_G (z : ℍ) {k : ℕ} (hk : 3 ≤ k) :
    (standardPair z).G k = 2 * riemannZeta k * E hk z := by
  let L := standardPair z
  calc
    L.G k = ∑' v : Fin 2 → ℤ, eisSummand k v z := by
      change (∑' l : L.lattice, ((l : ℂ) ^ k)⁻¹) = _
      rw [← L.latticeEquivProd.symm.toEquiv.tsum_eq,
        ← (Equiv.prodComm ℤ ℤ).tsum_eq, ← (finTwoArrowEquiv ℤ).symm.tsum_eq]
      apply tsum_congr
      intro p
      change (((L.latticeEquivProd.symm (p.2, p.1) : L.lattice) : ℂ) ^ k)⁻¹ =
        ((p.1 : ℂ) * z + p.2) ^ (-(k : ℤ))
      rw [PeriodPair.latticeEquiv_symm_apply, zpow_neg, zpow_natCast]
      simp only [L, standardPair, mul_one, add_comm]
    _ = 2 * riemannZeta k * E hk z := by
      rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk z]
      change _ = 2 * riemannZeta k * (1 / 2 * eisensteinSeries (N := 1) 0 k z)
      ring

private theorem zeta_six : riemannZeta 6 = (π : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (by decide : 3 ≠ 0)
  norm_num [show bernoulli 6 = 1 / 42 by decide +kernel, Nat.factorial] at h
  rw [h]
  ring

private theorem standardPair_g₂ (z : ℍ) :
    (standardPair z).g₂ = 4 / 3 * (π : ℂ) ^ 4 * E₄ z := by
  rw [PeriodPair.g₂, standardPair_G z (by decide : 3 ≤ 4), Nat.cast_ofNat, riemannZeta_four]
  change 60 * (2 * ((π : ℂ) ^ 4 / 90) * E₄ z) = _
  ring

private theorem standardPair_g₃ (z : ℍ) :
    (standardPair z).g₃ = 8 / 27 * (π : ℂ) ^ 6 * E₆ z := by
  rw [PeriodPair.g₃, standardPair_G z (by decide : 3 ≤ 6), Nat.cast_ofNat, zeta_six]
  change 140 * (2 * ((π : ℂ) ^ 6 / 945) * E₆ z) = _
  ring

/-- Surjectivity for genuine ordered period pairs, including a certificate
that the lattice discriminant is nonzero. -/
theorem exists_lattice_j (j₀ : ℂ) :
    ∃ L : PeriodPair, 0 < (ratio L).im ∧ L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 ∧
      latticeJ L = j₀ := by
  obtain ⟨z, hz⟩ := exists_modular_j j₀
  have hd : (standardPair z).g₂ ^ 3 - 27 * (standardPair z).g₃ ^ 2 =
      (2 * (π : ℂ)) ^ 12 * Δ z := by
    rw [standardPair_g₂, standardPair_g₃, discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hc : (2 * (π : ℂ)) ^ 12 ≠ 0 := pow_ne_zero _ (mul_ne_zero (by norm_num) hπ)
  refine ⟨standardPair z, ?_, ?_, ?_⟩
  · change 0 < ((z : ℂ) / 1).im
    rw [div_one]
    exact z.im_pos
  · rw [hd]
    exact mul_ne_zero hc (discriminant_ne_zero z)
  · rw [latticeJ, invariantJ, hd, standardPair_g₂, ← hz,
      div_eq_div_iff (mul_ne_zero hc (discriminant_ne_zero z)) (discriminant_ne_zero z)]
    ring

end CmPeriodsRidout.CurveBridge
