import OMAStatements.S_mo_150238
import Mathlib

-- N t is the inverse of M t by direct multiplication; its (0,0) entry -t is unbounded below
-- (take t = |b| + 1).

open OMA.S_mo_150238 in
theorem OMA.solution : type_of% @OMA.S_mo_150238.main := by
  constructor
  · intro t
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [M, N, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [N]
  · intro b
    refine ⟨|b| + 1, by positivity, ?_⟩
    have h : N (|b| + 1) 0 0 = -(|b| + 1) := by simp [N]
    rw [h]
    linarith [neg_abs_le b]
