import OMAStatements.S_mse_301615
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_301615.main := by
  have h : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, i * i.factorial + 1 = (n + 1).factorial := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Nat.factorial_succ (k + 1)]
      nlinarith [ih]
  intro n _
  have := h n
  omega
