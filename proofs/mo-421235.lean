import OMAStatements.S_mo_421235

theorem OMA.solution : type_of% @OMA.S_mo_421235.main := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_succ, OMA.S_mo_421235.sample, Fin.val_succ, Fin.val_zero]
  · norm_num [Fin.sum_univ_succ, OMA.S_mo_421235.sample, Fin.val_succ, Fin.val_zero]
  · intro n w
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hn]
    fin_cases w <;> norm_num [OMA.S_mo_421235.sample]
