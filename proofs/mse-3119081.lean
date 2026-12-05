import OMAStatements.S_mse_3119081
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3119081.main := by
  intro n
  have h0 : Nat.Coprime (5 ^ n) (6 ^ n) := Nat.Coprime.pow n n (by norm_num)
  obtain ⟨u, v, h⟩ := Nat.isCoprime_iff_coprime.2 h0
  rw [← Nat.isCoprime_iff_coprime]
  refine ⟨6 * u - 5 * v, -u + v, ?_⟩
  push_cast at h ⊢
  linear_combination h
