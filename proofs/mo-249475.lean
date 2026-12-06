import OMAStatements.S_mo_249475
import Mathlib

/-! Direct computation: `A * B = !![1, 0; 0, 0]` and `B * A = !![0, 0; 0, 1]`; the sum is the
identity, the difference is `!![1, 0; 0, -1]`, and they differ in the lower right entry. All three
claims are decidable statements about `2 × 2` integer matrices. -/

theorem OMA.solution : type_of% @OMA.S_mo_249475.main := by
  have h : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 0; 1, 0] +
        !![0, 0; 1, 0] * !![0, 1; 0, 0] = 1 ∧
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 0; 1, 0] -
        !![0, 0; 1, 0] * !![0, 1; 0, 0] = !![1, 0; 0, -1] ∧
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) * !![0, 0; 1, 0] +
        !![0, 0; 1, 0] * !![0, 1; 0, 0] ≠
      !![0, 1; 0, 0] * !![0, 0; 1, 0] - !![0, 0; 1, 0] * !![0, 1; 0, 0] := by
    decide
  exact h
