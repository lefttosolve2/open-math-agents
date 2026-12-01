import OMAStatements.S_mo_44068
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_44068.main := by
  dsimp only
  have h2 : (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℕ) ^ 2 = !![1, 1; 1, 0] + 1 := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro n hn
  rw [pow_add, h2, mul_add, mul_one, ← pow_succ, Matrix.add_apply]
