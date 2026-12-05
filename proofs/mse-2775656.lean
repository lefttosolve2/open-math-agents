import OMAStatements.S_mse_2775656
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2775656.main := by
  intro m n hmn h3
  have e := Nat.fib_add (n - m - 1) n
  have i1 : n - m - 1 + 1 = n - m := by omega
  rw [i1] at e
  rw [← e]
  obtain ⟨s, hs⟩ := h3
  have i2 : n - m - 1 + n + 1 = 3 * (n - s) := by omega
  rw [i2, even_iff_two_dvd]
  have h := Nat.fib_dvd 3 (3 * (n - s)) (dvd_mul_right 3 _)
  have f3 : Nat.fib 3 = 2 := by decide
  rw [f3] at h
  exact h
