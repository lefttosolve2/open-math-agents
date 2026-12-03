import OMAStatements.S_mo_220082

theorem OMA.solution : type_of% @OMA.S_mo_220082.main := by
  intro H _ _ ψ a w s R E hψ hR hw hE
  have hn : ‖∑ i ∈ s, a i • ψ i‖ ^ 2 = ∑ i ∈ s, (a i) ^ 2 := by
    simpa [real_inner_self_eq_norm_sq, pow_two] using hψ.inner_sum a a s
  rw [hn, le_div_iff₀ hR, Finset.sum_mul]
  apply le_trans _ hE
  exact Finset.sum_le_sum fun i hi => by
    rw [mul_comm ((a i) ^ 2)]
    exact mul_le_mul_of_nonneg_right (hw i hi) (sq_nonneg (a i))
