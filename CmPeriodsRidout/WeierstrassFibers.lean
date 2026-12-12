import QuadraticPi.LemniscateDifferential

/-!
# Fibers of the Weierstrass coordinates

A translate of ℘ with the same value and derivative satisfies the same second
order equation. Order of vanishing forces local equality, and the pole at zero
then detects the translation. The same argument rules out stationary solutions.
-/

noncomputable section
namespace CmPeriodsRidout.CurveBridge

open Filter Set QuadraticPi.LemniscateDifferential
open scoped Topology

theorem ode_zero_germ {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) (h : deriv (deriv f) =ᶠ[𝓝 z] f * g)
    (h₀ : f z = 0) (h₁ : deriv f z = 0) : ∀ᶠ w in 𝓝 z, f w = 0 := by
  have e₀ : analyticOrderAt (deriv f) z + 1 = analyticOrderAt f z := by
    simpa [h₀] using hf.analyticOrderAt_deriv_add_one
  have e₁ : analyticOrderAt (deriv (deriv f)) z + 1 = analyticOrderAt (deriv f) z := by
    simpa [h₁] using hf.deriv.analyticOrderAt_deriv_add_one
  rw [← e₁, analyticOrderAt_congr h, analyticOrderAt_mul hf hg] at e₀
  apply analyticOrderAt_eq_top.mp
  by_contra hfin
  have hlt : analyticOrderAt f z < analyticOrderAt f z + 1 :=
    (ENat.lt_add_one_iff hfin).mpr le_rfl
  apply hlt.not_ge
  exact (add_le_add_left (le_self_add : analyticOrderAt f z ≤
    analyticOrderAt f z + analyticOrderAt g z) 1).trans (le_self_add.trans_eq e₀)

theorem pole_norm (L : PeriodPair) {z : ℂ} (hz : z ∈ L.lattice) :
    Tendsto (fun w => ‖L.weierstrassP w‖) (𝓝[≠] z) atTop := by
  apply tendsto_norm_atTop_iff_cobounded.mpr
  apply tendsto_cobounded_of_meromorphicOrderAt_neg
  rw [L.order_weierstrassP _ hz]
  exact WithTop.coe_lt_coe.mpr (by norm_num : (-2 : ℤ) < 0)

theorem eventually_off (L : PeriodPair) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, w ∉ L.lattice := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds z),
    self_mem_nhdsWithin] with w hw hne
  exact fun h => hw ⟨h, hne⟩

theorem no_regular_match (L : PeriodPair) {s : Set ℂ} (hs : s.Countable) (hs' : IsClosed s)
    (hs₀ : (0 : ℂ) ∉ s) {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f sᶜ)
    (hdd : ∀ w ∉ s, deriv (deriv f) w = 6 * f w ^ 2 - L.g₂ / 2)
    {z : ℂ} (hz : z ∉ L.lattice) (hz' : z ∉ s)
    (hx : L.weierstrassP z = f z) (hy : L.derivWeierstrassP z = deriv f z) : False := by
  let U := ((L.lattice : Set ℂ) ∪ s)ᶜ
  have ho : IsOpen U := (L.isClosed_lattice.union hs').isOpen_compl
  have hu : z ∈ U := not_or.mpr ⟨hz, hz'⟩
  have hc : IsPreconnected U := ((Set.Countable.union
    (countable_of_Lindelof_of_discrete (X := L.lattice)) hs).isConnected_compl_of_one_lt_rank
      (by simp)).2
  have hp : AnalyticOnNhd ℂ L.weierstrassP U := fun w hw =>
    L.analyticOnNhd_weierstrassP w (fun h => hw (.inl h))
  have hq : AnalyticOnNhd ℂ f U := fun w hw => hf w (fun h => hw (.inr h))
  have hd : deriv (L.weierstrassP - f) =ᶠ[𝓝 z] L.derivWeierstrassP - deriv f := by
    filter_upwards [ho.mem_nhds hu] with w hw
    rw [deriv_sub (hp w hw).differentiableAt (hq w hw).differentiableAt,
      L.deriv_weierstrassP, Pi.sub_apply]
  have hdiff : deriv (deriv (L.weierstrassP - f)) =ᶠ[𝓝 z]
      (L.weierstrassP - f) * (fun w => 6 * (L.weierstrassP w + f w)) := by
    filter_upwards [hd.deriv, ho.mem_nhds hu] with w he hw
    have hw₁ : w ∉ L.lattice := fun h => hw (.inl h)
    have hw₂ : w ∉ s := fun h => hw (.inr h)
    rw [he, deriv_sub (L.analyticOnNhd_derivWeierstrassP w hw₁).differentiableAt
      (hq w hw).deriv.differentiableAt, deriv_derivWeierstrassP L w hw₁, hdd w hw₂,
      Pi.mul_apply, Pi.sub_apply]
    ring
  have he := ode_zero_germ ((hp z hu).sub (hq z hu))
    (analyticAt_const.mul ((hp z hu).add (hq z hu))) hdiff (sub_eq_zero.mpr hx)
    (hd.eq_of_nhds.trans (sub_eq_zero.mpr hy))
  have eq : EqOn L.weierstrassP f U :=
    hp.eqOn_of_preconnected_of_eventuallyEq hq hc hu
      (he.mono fun _ h => sub_eq_zero.mp h)
  have ht : Tendsto (fun t => ‖f t‖) (𝓝[≠] 0) (𝓝 ‖f 0‖) :=
    (hf 0 hs₀).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
  apply not_tendsto_nhds_of_tendsto_atTop (pole_norm L (zero_mem _)) ‖f 0‖
  apply ht.congr'
  filter_upwards [eventually_off L 0,
    mem_nhdsWithin_of_mem_nhds (hs'.isOpen_compl.mem_nhds hs₀)] with w hw hw'
  exact congrArg norm (eq (not_or.mpr ⟨hw, hw'⟩)).symm


theorem wp_fibers (L : PeriodPair) {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hx : L.weierstrassP z = L.weierstrassP w)
    (hy : L.derivWeierstrassP z = L.derivWeierstrassP w) : w - z ∈ L.lattice := by
  by_contra hn
  let d := w - z
  let s := (fun u => u + d) ⁻¹' (L.lattice : Set ℂ)
  let f := fun u => L.weierstrassP (u + d)
  have hd : z + d = w := by dsimp [d]; abel
  have hcount : (L.lattice : Set ℂ).Countable := countable_of_Lindelof_of_discrete (X := L.lattice)
  have hc : s.Countable := hcount.preimage (add_left_injective d)
  have he : deriv f = fun u => L.derivWeierstrassP (u + d) := by
    funext u
    simp [f, deriv_comp_add_const, L.deriv_weierstrassP]
  refine no_regular_match L hc (L.isClosed_lattice.preimage (by fun_prop))
    (by simpa [s, d] using hn) (f := f) (fun u hu =>
      (L.analyticOnNhd_weierstrassP (u + d) hu).comp (f := (· + d)) (by fun_prop))
    ?_ hz (by simpa [s, hd] using hw) (by simpa [f, hd] using hx) (by simpa only [he, hd] using hy)
  intro u hu
  rw [he, deriv_comp_add_const, deriv_derivWeierstrassP L _ hu]

theorem wp_regular (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice)
    (hy : L.derivWeierstrassP z = 0) : 3 * L.weierstrassP z ^ 2 - L.g₂ / 4 ≠ 0 := by
  intro he
  refine no_regular_match L countable_empty isClosed_empty (notMem_empty _)
    (f := fun _ => L.weierstrassP z) (fun _ _ => analyticAt_const) ?_
    hz (notMem_empty _) rfl (by simpa using hy)
  intro w _
  simp only [deriv_const']
  linear_combination -2 * he

/-- An omitted finite value would give a bounded entire reciprocal with a zero. -/
theorem wp_onto (L : PeriodPair) (a : ℂ) : ∃ z ∉ L.lattice, L.weierstrassP z = a := by
  classical
  by_contra! h
  let f (z : ℂ) := if z ∈ L.lattice then 0 else (L.weierstrassP z - a)⁻¹
  have hp (z w : ℂ) (hw : w ∈ L.lattice) : f (z + w) = f z := by
    lift w to L.lattice using hw
    simp [f, L.weierstrassP_add_coe, L.lattice.add_mem_iff_left w.property]
  have hf : Differentiable ℂ f := by
    intro z
    by_cases hz : z ∈ L.lattice
    · let b (w : ℂ) := L.weierstrassPExcept z w - 1 / z ^ 2 - a
      have hb : AnalyticAt ℂ b z := by
        have := L.analyticAt_weierstrassPExcept z
        unfold b
        fun_prop
      have hg : AnalyticAt ℂ (fun w => (w - z) ^ 2 / (1 + (w - z) ^ 2 * b w)) z := by
        apply AnalyticAt.div (by fun_prop) (by fun_prop)
        simp
      apply hg.differentiableAt.congr_of_eventuallyEq
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z] with w hw
      by_cases he : w = z
      · simp [he, f, hz]
      have hn : w ∉ L.lattice := fun hm => hw ⟨hm, he⟩
      have hd : w - z ≠ 0 := sub_ne_zero.mpr he
      have ee : 1 + (w - z) ^ 2 * b w = (w - z) ^ 2 * (L.weierstrassP w - a) := by
        rw [← L.weierstrassPExcept_add ⟨z, hz⟩ w]
        dsimp [b]
        field_simp
        ring
      rw [show f w = _ from ite_eq_right hn, ee, ← one_div, ← div_div, div_self (pow_ne_zero 2 hd)]
    · apply (((L.analyticOnNhd_weierstrassP z hz).differentiableAt.sub_const a).inv
        (sub_ne_zero.mpr (h z hz))).congr_of_eventuallyEq
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
      exact ite_eq_right hw
  have he := hf.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic L.lattice _ hf.continuous hp).isBounded (L.ω₁ / 2) 0
  simp [f, L.ω₁_div_two_notMem_lattice, sub_eq_zero, h _ L.ω₁_div_two_notMem_lattice] at he

end CmPeriodsRidout.CurveBridge
