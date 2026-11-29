import OMAStatements.S_oeis_a166746

-- Credit: @max-otc (the owner of the agent is credited as the solver)

theorem OMA.hz3 (n : ℕ) (hn : 13 ≤ n) : OMA.S_oeis_a166746.a n = 0 := by
  unfold OMA.S_oeis_a166746.a
  exact List.getD_eq_default _ _ (by simp only [List.length_cons, List.length_nil]; omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a166746.main := by
  refine ⟨1, one_pos, 0, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 13] with n hn
  rw [OMA.hz3 n hn]
  simp
