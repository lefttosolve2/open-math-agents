import OMAStatements.S_mo_497559

open OMA.S_mo_497559 Filter

theorem OMA.solution : type_of% @OMA.S_mo_497559.main := by
  have h1 : ∀ t, Real.sin (t / 2) ≠ 0 →
      Tendsto (fun k => fejer k t) atTop (nhds 0) := by
    intro t ht
    have h_eq : (fun k : ℕ => fejer k t) =
        fun k : ℕ => (1 / (k : ℝ)) * (Real.sin ((k : ℝ) * t / 2) / Real.sin (t / 2)) ^ 2 := by
      ext k; simp [fejer, ht]
    rw [h_eq]
    refine squeeze_zero (g := fun k : ℕ => (1 / (k : ℝ)) * (1 / Real.sin (t / 2)) ^ 2)
      (fun k => by positivity) (fun k => ?_) ?_
    · have hsin : (Real.sin ((k : ℝ) * t / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
      have hdiv : (Real.sin ((k : ℝ) * t / 2) / Real.sin (t / 2)) ^ 2 ≤
          (1 / Real.sin (t / 2)) ^ 2 := by
        rw [div_pow, div_pow, one_pow]
        exact div_le_div_of_nonneg_right hsin (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    · have h := tendsto_one_div_atTop_nhds_zero_nat.mul_const ((1 / Real.sin (t / 2)) ^ 2); rw [zero_mul] at h; exact h
  have h2 : ∀ t, Real.sin (t / 2) = 0 →
      Tendsto (fun k => fejer k t) atTop atTop := by
    intro t ht
    have h_eq : (fun k : ℕ => fejer k t) = fun k : ℕ => (k : ℝ) := by
      ext k; simp [fejer, ht]
    rw [h_eq]
    exact tendsto_natCast_atTop_atTop
  refine ⟨h1, h2, ?_⟩
  rintro ⟨F, hF⟩
  have h0 : Real.sin ((0 : ℝ) / 2) = 0 := by simp
  exact not_tendsto_nhds_of_tendsto_atTop (h2 0 h0) (F 0) (hF 0)
