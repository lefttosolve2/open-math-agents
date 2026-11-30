import OMAStatements.S_mo_44068
import Mathlib

open OMA.S_mo_44068

theorem OMA.solution : type_of% @OMA.S_mo_44068.main := by
  intro M
  have hM : M ^ 2 = M + 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨by simp [M], ?_, ?_⟩
  · rw [hM]; simp [M]
  · intro n _
    have : M ^ (n + 2) = M ^ (n + 1) + M ^ n := by
      calc M ^ (n + 2) = M ^ n * M ^ 2 := by rw [pow_add]
        _ = M ^ n * (M + 1) := by rw [hM]
        _ = M ^ (n + 1) + M ^ n := by rw [mul_add, mul_one, pow_succ]
    rw [this]; rfl
