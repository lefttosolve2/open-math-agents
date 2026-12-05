import OMAStatements.S_mse_925558
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_925558.main := by
  intro y h0 hs
  have key : ∀ n, 1 ≤ y n ∧ y n ≤ 3 / 2 := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      norm_num
    | succ k ih =>
      rw [hs k]
      constructor <;> linarith [ih.1, ih.2]
  refine ⟨3 / 2, fun n => ?_⟩
  rw [abs_le]
  constructor <;> linarith [(key n).1, (key n).2]
