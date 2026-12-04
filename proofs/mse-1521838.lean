import OMAStatements.S_mse_1521838
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1521838.main := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  clear hn
  rw [show j + 1 + 1 = j + 2 by ring, show 2 * (j + 1) - 1 = 2 * j + 1 by omega]
  induction j with
  | zero => norm_num
  | succ k ih =>
    have e : 4 ^ (k + 1 + 2) + 5 ^ (2 * (k + 1) + 1) =
        4 * (4 ^ (k + 2) + 5 ^ (2 * k + 1)) + 21 * 5 ^ (2 * k + 1) := by ring
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right ih 4) (dvd_mul_right 21 _)
