import QuadraticPi.LemniscateDataConstruction

noncomputable section

namespace CmPeriodsRidout

open QuadraticPi OAI.PiExponent SeparatedWeightPA

/-- Choose from an unbounded family while satisfying all successive EPA thresholds. -/
theorem exists_tuple_above_thresholds (m : ℕ) (T : Thresholds m) (X : ℝ)
    (Good : ℤ → ℕ → Prop) (hgood : ∀ Q : ℕ, ∃ p q, Q ≤ q ∧ Good p q) :
    ∃ (p : Fin m → ℤ) (q : Fin m → ℕ),
      (∀ i, 2 ≤ q i ∧ Good (p i) (q i)) ∧
      AboveThresholds T (LemniscateInterpolationMatrix.rationalLogWeights q) ∧
      (∀ i, X < MatrixArithmetic.logWeights q i) := by
  obtain ⟨R, hXR, _⟩ := exists_rat_btwn (lt_add_one X)
  let T' : Thresholds m := fun i previous => max (T i previous) R
  have hchoose (Y : ℝ) :
      ∃ (p : ℤ) (q : ℕ), 2 ≤ q ∧ Good p q ∧
        Y < MatrixArithmetic.logWeights (fun _ : Fin 1 => q) 0 := by
    obtain ⟨Q, hQ⟩ := exists_nat_gt (Real.exp Y)
    obtain ⟨p, q, hq, hp⟩ := hgood (max 2 Q)
    have h2 := (le_max_left _ _).trans hq
    have hlog : Y < Real.log (q : ℝ) := by
      have hQq : (Q : ℝ) ≤ q := by exact_mod_cast (le_max_right _ _).trans hq
      simpa using Real.log_lt_log (Real.exp_pos Y) (hQ.trans_le hQq)
    exact ⟨p, q, h2, hp, hlog.trans_le (Nat.le_ceil _)⟩
  let next (k : ℕ) (prev : Fin k → ℤ × ℕ) : ℤ × ℕ :=
    if hk : k < m then
      let Y := (T' ⟨k, hk⟩ (fun j => ⌈Real.log ((prev j).2 : ℝ)⌉₊) : ℝ)
      let p := (hchoose Y).choose
      let q := (hchoose Y).choose_spec.choose
      (p, q)
    else (0, 0)
  let seq : ℕ → ℤ × ℕ := Nat.lt_wfRel.wf.fix (fun k f => next k (fun j => f j j.isLt))
  let p (i : Fin m) := (seq i).1
  let q (i : Fin m) := (seq i).2
  have hseq (i : Fin m) :
      2 ≤ q i ∧ Good (p i) (q i) ∧
      (T' i (fun j => LemniscateInterpolationMatrix.rationalLogWeights q
        ⟨j, j.isLt.trans i.isLt⟩) : ℝ) < MatrixArithmetic.logWeights q i := by
    have hs : seq i = next i (fun j => seq j) := by
      dsimp only [seq]
      rw [WellFounded.fix_eq]
    have ht (j : Fin i.val) :
        LemniscateInterpolationMatrix.rationalLogWeights q ⟨j, j.isLt.trans i.isLt⟩ =
          (⌈Real.log ((seq j).2 : ℝ)⌉₊ : ℚ) := rfl
    simp_rw [ht]
    dsimp only [p, q, MatrixArithmetic.logWeights]
    rw [hs]
    simpa only [next, dite_eq_left i.isLt, MatrixArithmetic.logWeights] using
      (hchoose (T' i (fun j => (⌈Real.log ((seq j).2 : ℝ)⌉₊ : ℚ)) : ℝ)).choose_spec.choose_spec
  refine ⟨p, q, fun i => ⟨(hseq i).1, (hseq i).2.1⟩,
    ⟨fun i => ?_, fun i => ?_⟩, fun i => ?_⟩
  · have hpos := MatrixArithmetic.ceil_log_weight_pos (hseq i).1
    change (0 : ℚ) < (⌈Real.log (q i : ℝ)⌉₊ : ℚ)
    exact_mod_cast (show 0 < (⌈Real.log (q i : ℝ)⌉₊ : ℝ) from hpos)
  · let w := LemniscateInterpolationMatrix.rationalLogWeights q
    have ht : (T' i (previousWeights w i) : ℝ) < ((w i : ℚ) : ℝ) := by
      change _ < ((LemniscateInterpolationMatrix.rationalLogWeights q i : ℚ) : ℝ)
      rw [LemniscateInterpolationMatrix.rationalLogWeights_cast]
      exact (hseq i).2.2
    have hr : T' i (previousWeights w i) < w i := by exact_mod_cast ht
    exact (show T i (previousWeights w i) ≤ T' i (previousWeights w i) from
      le_max_left _ _).trans_lt hr
  · have hR : (R : ℝ) ≤ (T' i (fun j => LemniscateInterpolationMatrix.rationalLogWeights q
        ⟨j, j.isLt.trans i.isLt⟩) : ℝ) := by exact_mod_cast (le_max_right _ _)
    exact hXR.trans (hR.trans_lt (hseq i).2.2)

end CmPeriodsRidout
