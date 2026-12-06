import OMAStatements.S_mo_44068
import Mathlib

/-!
# Proof of MO 44068: Closed walks on the loop-plus-edge graph

Since `M = !![1, 1; 1, 0]` satisfies `M ^ 2 = M + 1`, multiplying by `M ^ n` yields
`M ^ (n + 2) = M ^ (n + 1) + M ^ n`, whose `(0, 0)` entry gives the Fibonacci recurrence.
-/

theorem OMA.solution : type_of% @OMA.S_mo_44068.main := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℕ := !![1, 1; 1, 0]
  have hM2 : M ^ 2 = M + 1 := by
    rw [sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_⟩
  · simp [M]
  · rw [hM2]; simp [M]
  · intro n _
    have hpow : M ^ (n + 2) = M ^ (n + 1) + M ^ n := by
      calc
        M ^ (n + 2) = M ^ n * M ^ 2 := pow_add M n 2
        _ = M ^ n * (M + 1) := by rw [hM2]
        _ = M ^ n * M + M ^ n * 1 := mul_add _ _ _
        _ = M ^ (n + 1) + M ^ n := by rw [← pow_succ, mul_one]
    rw [hpow, Matrix.add_apply]
