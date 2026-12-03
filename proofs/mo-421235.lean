import OMAStatements.S_mo_421235

open OMA.S_mo_421235

theorem OMA.solution : type_of% @OMA.S_mo_421235.main := by
  have h₀ : sample 0 = 1 := rfl
  have h₁ : sample 1 = -1 := rfl
  have h₂ : sample 2 = 0 := rfl
  have h₃ : sample 3 = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_four, h₀, h₁, h₂, h₃]
  · norm_num [Fin.sum_univ_four, h₀, h₁, h₂, h₃]
  · intro n w
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hn]
    fin_cases w <;> norm_num [sample]
