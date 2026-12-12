import OMAStatements.S_mse_62178
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_62178.main := by
  have hall : ∀ n : ℕ, 7 ≤ n → 2 * (n + 5) ^ 2 < n ^ 3 := by
    intro n hn
    nlinarith [Nat.mul_le_mul_right (n * n) hn, Nat.mul_le_mul_right n hn]
  refine ⟨⟨by norm_num, ?_⟩, hall⟩
  intro n hn
  simp only [Set.mem_setOf_eq] at hn
  by_contra h
  push_neg at h
  interval_cases n <;> first | omega | norm_num at hn
