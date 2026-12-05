import OMAStatements.S_mo_421235

namespace OMA.P_mo_421235

open OMA.S_mo_421235

theorem solution : type_of% @OMA.S_mo_421235.main := by
  refine ⟨?_, ?_, fun n w => ?_⟩
  · simp [Fin.sum_univ_four, sample]
  · simp [Fin.sum_univ_four, sample]
    norm_num
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [hcast, mul_div_cancel_left₀ _ hpos]
    fin_cases w <;> norm_num [sample]

end OMA.P_mo_421235

theorem OMA.solution : type_of% @OMA.S_mo_421235.main :=
  OMA.P_mo_421235.solution
