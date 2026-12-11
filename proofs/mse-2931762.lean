import OMAStatements.S_mse_2931762
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2931762.main := by
  intro f h1 hf
  have step : ∀ m : ℤ, f (m + 1) = f m + 1001 := by
    intro m
    have := hf m 1 (Or.inr rfl)
    rw [mul_one, h1] at this
    linarith
  have key : ∀ k : ℕ, f ((k : ℤ) + 1) = 2 + 1001 * k := by
    intro k
    induction k with
    | zero => simpa using h1
    | succ j ih =>
      push_cast
      rw [step, ih]
      ring
  have := key 9998
  norm_num at this
  exact this
