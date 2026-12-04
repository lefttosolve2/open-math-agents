import OMAStatements.S_mo_267862
import Mathlib

-- w = the 3-cycle i -> i+1. Then InBoth w A forces A 0 1 = A 0 2 = 0.
-- X = I + E12 is in both; Y = Z = I + E01 (an involution mod 2); Y X Z = I + E12 + E02
-- has a nonzero (0,2) entry, so it is not in both.

open OMA.S_mo_267862 in
theorem OMA.solution : type_of% @OMA.S_mo_267862.main := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hYY : (!![1, 1, 0; 0, 1, 0; 0, 0, 1] : M) * !![1, 1, 0; 0, 1, 0; 0, 0, 1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h11]
  refine ⟨finRotate 3, !![1, 0, 0; 0, 1, 1; 0, 0, 1], !![1, 1, 0; 0, 1, 0; 0, 0, 1],
    !![1, 1, 0; 0, 1, 0; 0, 0, 1], ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, hYY, hYY, ?_⟩
  · intro i; fin_cases i <;> simp
  · intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢
  · intro i; fin_cases i <;> simp [finRotate_succ_apply]
  · intro i j h; fin_cases i <;> fin_cases j <;> simp [finRotate_succ_apply] at h ⊢
  · intro i; fin_cases i <;> simp
  · intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢
  · rintro ⟨-, -, h⟩
    have h1 := h 2 1 (by decide)
    simp [finRotate_succ_apply, Matrix.mul_apply, Fin.sum_univ_three] at h1
