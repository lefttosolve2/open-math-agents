import OMAStatements.S_mse_4073345
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4073345.main := by
  intro x ⟨n, hn⟩
  have key : ∀ y : ZMod 210, y ^ 2 = 0 → y = 0 := by decide +kernel
  have h2 : ∀ m : ℕ, x ^ (2 ^ m) = 0 → x = 0 := by
    intro m
    induction m with
    | zero => intro h; simpa using h
    | succ m ih =>
      intro h
      apply ih
      apply key
      rw [← pow_mul, ← pow_succ]
      exact h
  exact h2 n (pow_eq_zero_of_le (Nat.lt_two_pow_self (n := n)).le hn)
