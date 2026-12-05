import OMAStatements.S_mo_402483

theorem OMA.solution : type_of% @OMA.S_mo_402483.main := by
  intro f g x b hx hf hg
  refine ⟨?_, ?_, ?_⟩
  · exact hf.fun_inv hx.ne'
  · convert (hg.fun_neg.fun_div (hf.fun_pow 2) (pow_ne_zero 2 hx.ne')) using 1 <;> (first | rfl | (field_simp [hx.ne'] <;> ring))
  · rw [le_div_iff₀ (pow_pos hx 3)]
    simp only [zero_mul, sub_nonneg]
