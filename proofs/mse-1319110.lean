import OMAStatements.S_mse_1319110
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1319110.main := by
  intro G _ _ hodd x y hxy
  obtain ⟨k, hk⟩ := hodd
  have key : ∀ z : G, (z ^ 2) ^ (k + 1) = z := by
    intro z
    rw [← pow_mul, show 2 * (k + 1) = Fintype.card G + 1 by omega, pow_succ, pow_card_eq_one, one_mul]
  rw [← key x, ← key y]
  exact congrArg (· ^ (k + 1)) hxy
