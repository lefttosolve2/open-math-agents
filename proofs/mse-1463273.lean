import OMAStatements.S_mse_1463273
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1463273.main := by
  intro n hn
  have h1 : Nat.sqrt n ^ 2 ≤ n := Nat.sqrt_le' n
  have h2 : n < (Nat.sqrt n + 1) ^ 2 := Nat.lt_succ_sqrt' n
  rcases Nat.eq_or_lt_of_le h1 with h | h
  · refine ⟨Nat.sqrt n, h.ge, ?_⟩
    rw [h]
    omega
  · refine ⟨Nat.sqrt n + 1, h2.le, ?_⟩
    have h' : Nat.sqrt n ^ 2 + 1 ≤ n := h
    generalize Nat.sqrt n = s at h' ⊢
    zify at h' ⊢
    nlinarith [sq_nonneg ((s : ℤ) - 1)]
