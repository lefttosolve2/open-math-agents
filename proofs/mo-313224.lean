import OMAStatements.S_mo_313224
import Mathlib

open OMA.S_mo_313224 Matrix

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313224.main) := by
  intro h
  let A : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 1, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
  have := h 4 A !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, -1, 1; 0, 0, 0, -1] ⟨?_, ?_, ?_⟩
    ⟨⟨!![1/2, 1/2, 0, -1/4; 0, 0, 1/4, 1/4; 1/2, -1/2, -1/4, 0; 0, 0, 1/4, -1/4],
      !![1, 1, 1, 0; 1, 0, -1, -1; 0, 2, 0, 2; 0, 2, 0, -2], ?_, ?_⟩, ?_⟩ A ⟨1, by simp⟩
  · simp [A, nnz, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Fintype.sum_prod_type, Fin.sum_univ_four] at this
  all_goals first
    | intro i j; fin_cases i <;> fin_cases j <;> simp
    | ext i j; fin_cases i <;> fin_cases j <;> simp [A, mul_apply, Fin.sum_univ_four] <;> norm_num
