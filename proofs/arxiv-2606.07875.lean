import OMAStatements.S_arxiv_2606_07875

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_07875.main := by
  intro H _ _ _ S T ρ η hρ hT hST
  have hb (v) : max (Real.sqrt ρ-η) 0 * ‖v‖ ≤ ‖S v‖ := by
    have ha : Real.sqrt ρ * ‖v‖ ≤ ‖T v‖ := by
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow,Real.sq_sqrt hρ.le]
      exact hT v
    have he := (S-T).le_opNorm v
    have hnorm := norm_sub_norm_le (T v) (S v)
    rw [norm_sub_rev] at hnorm
    change ‖S v - T v‖ ≤ ‖S-T‖ * ‖v‖ at he
    rw [max_mul_of_nonneg _ _ (norm_nonneg _), zero_mul, max_le_iff]
    refine ⟨?_,norm_nonneg _⟩
    nlinarith [mul_le_mul_of_nonneg_right hST (norm_nonneg v)]
  constructor
  · intro v
    simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg (le_max_right _ _) (norm_nonneg _)) (hb v) 2
  · intro h
    apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective S.toLinearMap)
    apply eq_bot_iff.mpr
    intro v hv
    have hz : S v = 0 := hv
    have h' := hb v
    rw [hz,norm_zero,max_eq_left (by linarith)] at h'
    have : ‖v‖ = 0 := by
      by_contra hn
      exact (not_lt_of_ge h') (mul_pos (sub_pos.mpr h) (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hn)))
    exact norm_eq_zero.mp this
