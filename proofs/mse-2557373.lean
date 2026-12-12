import OMAStatements.S_mse_2557373
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2557373.main := by
  intro a n
  have h5 : ∀ r : ℕ, r < 10 → r * (r ^ 4 % 10) % 10 = r := by decide
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (4 * (n + 1) + 1) = a ^ (4 * n + 1) * a ^ 4 := by ring
    rw [e, Nat.mul_mod, ih, Nat.pow_mod]
    exact h5 (a % 10) (Nat.mod_lt a (by norm_num))
