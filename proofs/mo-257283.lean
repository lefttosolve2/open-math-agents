import OMAStatements.S_mo_257283

open OMA.S_mo_257283 Matrix Set

theorem OMA.solution : type_of% @OMA.S_mo_257283.main := by
  classical
  intro m n A b hb
  have hc : Continuous (outputNorm A) := by
    unfold outputNorm
    simp only [mulVec, dotProduct]
    fun_prop
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) b).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hb⟩ hc.continuousOn
  have hb₀ : ‖x₀‖ ≤ b := by simpa using hx₀
  have hzero : outputNorm A 0 = 0 := by simp [outputNorm]
  have hsmul (t : ℝ) (ht : 0 ≤ t) : outputNorm A ((t : ℂ) • x₀) = t * outputNorm A x₀ := by
    unfold outputNorm
    simp [Matrix.mulVec_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht,
      Finset.mul_sum]
  refine ⟨x₀, hb₀, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨Finset.sum_nonneg (fun _ _ => norm_nonneg _), hmax (by simpa using hx)⟩
  · intro t ht
    by_cases H : outputNorm A x₀ = 0
    · have ht₀ : t = 0 := le_antisymm (H ▸ ht.2) ht.1
      exact ⟨0, by simpa using hb, hzero.trans ht₀.symm⟩
    · have hp : 0 < outputNorm A x₀ :=
        lt_of_le_of_ne (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Ne.symm H)
      let r := t / outputNorm A x₀
      have hr : 0 ≤ r := div_nonneg ht.1 hp.le
      have hr₁ : r ≤ 1 := (div_le_one hp).mpr ht.2
      refine ⟨(r : ℂ) • x₀, ?_, ?_⟩
      · change ‖(r : ℂ) • x₀‖ ≤ b
        simpa [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] using
          (mul_le_of_le_one_left (norm_nonneg x₀) hr₁).trans hb₀
      · rw [hsmul r hr]
        exact div_mul_cancel₀ t H
