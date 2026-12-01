import OMAStatements.S_mo_405202

theorem OMA.solution : type_of% @OMA.S_mo_405202.main := by
  intro F G hF hG x hx
  obtain ⟨hFn, hFx⟩ := hF x hx
  obtain ⟨hGn, hGx⟩ := hG x hx
  rw [hx]
  simp only [one_pow, neg_smul, one_smul]
  refine ⟨?_, ?_⟩
  · have hsq : ‖-F x + (2 * inner ℝ (F x) (G x)) • G x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
        inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hFn, hGn,
        real_inner_comm (F x) (G x), RCLike.conj_to_real]
      ring
    have h0 : 0 ≤ ‖-F x + (2 * inner ℝ (F x) (G x)) • G x‖ := norm_nonneg _
    nlinarith
  · simp [inner_add_left, inner_neg_left, inner_smul_left, hFx, hGx]
