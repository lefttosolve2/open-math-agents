import OMAStatements.S_mo_149397

theorem OMA.solution : type_of% @OMA.S_mo_149397.main := by
  intro n hn X t ht
  by_contra hne
  push_neg at hne
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlt : ∑ i, X i < ∑ _i : Fin n, t := by
    apply Finset.sum_lt_sum_of_nonempty
    · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
    · intro i _; exact hne i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  rw [le_div_iff₀ hn'] at ht
  linarith
