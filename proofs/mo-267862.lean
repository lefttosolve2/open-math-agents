import OMAStatements.S_mo_267862
import Mathlib

open OMA.S_mo_267862

theorem OMA.solution : type_of% @OMA.S_mo_267862.main := by
  refine ⟨finRotate 3, !![1, 0, 0; 0, 1, 1; 0, 0, 1], !![1, 1, 0; 0, 1, 0; 0, 0, 1],
    !![1, 1, 0; 0, 1, 0; 0, 0, 1], ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i; fin_cases i <;> rfl
    · intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
    · intro i; fin_cases i <;> rfl
    · intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  · refine ⟨?_, ?_⟩
    · intro i; fin_cases i <;> rfl
    · intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hij; decide)
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · intro h
    have := h.2.2 2 1 (by decide)
    revert this
    decide
