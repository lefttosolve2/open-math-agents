import OMAStatements.S_mse_2113656
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2113656.main := by
  intro n
  induction n with
  | zero => simp [Nat.factorial]
  | succ n ih =>
    have hF := Nat.factorial_pos (n + 2)
    have e : (n + 1 + 2).factorial = (n + 3) * (n + 2).factorial := Nat.factorial_succ (n + 2)
    have e2 : (n + 1 + 1) * (n + 1 + 1).factorial = (n + 2) * (n + 2).factorial := rfl
    rw [Finset.sum_range_succ, ih, e, e2]
    generalize (n + 2).factorial = F at hF ⊢
    have hG : (n + 3) * F = (n + 2) * F + F := by ring
    rw [hG]
    generalize (n + 2) * F = G
    omega
