import OMAStatements.S_mo_381308
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h1 : Real.sqrt n ≤ Real.sqrt ((n : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have h2 : (0 : ℝ) ≤ (n : ℝ) + Real.sqrt n := by positivity
  have h3 : ⌊(n : ℝ) + Real.sqrt n⌋₊ + 1 ≤
      ⌊((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ)⌋₊ := by
    rw [← Nat.floor_add_one h2]
    apply Nat.floor_le_floor
    push_cast
    linarith
  show ⌊(n : ℝ) + Real.sqrt n⌋₊ < ⌊((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ)⌋₊
  omega
