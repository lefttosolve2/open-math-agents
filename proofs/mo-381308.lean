import OMAStatements.S_mo_381308
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h1 : ((n : ℝ) + Real.sqrt n) + 1 ≤ ((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    have : Real.sqrt n ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
    push_cast at this ⊢
    linarith
  have h0 : (0 : ℝ) ≤ (n : ℝ) + Real.sqrt n := by positivity
  have h2 : ⌊(n : ℝ) + Real.sqrt n⌋₊ + 1 = ⌊(n : ℝ) + Real.sqrt n + 1⌋₊ := by
    rw [Nat.floor_add_one h0]
  have h3 : ⌊(n : ℝ) + Real.sqrt n + 1⌋₊ ≤ ⌊((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ)⌋₊ :=
    Nat.floor_le_floor h1
  show ⌊(n : ℝ) + Real.sqrt n⌋₊ < ⌊((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ)⌋₊
  omega
