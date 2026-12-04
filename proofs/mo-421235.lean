import OMAStatements.S_mo_421235
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421235.main := by
  have e2 : (2 : Fin 4) ≠ 0 := by decide
  have e3 : (3 : Fin 4) ≠ 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Fin.sum_univ_four, OMA.S_mo_421235.sample, e2, e3]
  · norm_num [Fin.sum_univ_four, OMA.S_mo_421235.sample, e2, e3]
  · intro n w
    have hn : (n : ℝ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h : (∑ _i : Fin (n+1), (OMA.S_mo_421235.sample w)^2) / (n+1 : ℝ)
        = (OMA.S_mo_421235.sample w)^2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    rw [h]
    fin_cases w <;> norm_num [OMA.S_mo_421235.sample, abs_of_pos, abs_of_neg]
