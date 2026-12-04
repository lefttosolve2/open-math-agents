import OMAReductions.R_oeis_a007531_R1
import Mathlib

/-! Finite half: `k ≤ 6` gives `k! ≤ 720`, while `n ≥ 10` gives `n^3 - n ≥ 990`; the remaining
cases `n ≤ 9`, `k ≤ 6` are checked by `decide`. -/

open Nat in
theorem OMA.solution : OMA.R_oeis_a007531_R1.H1 := by
  intro n k hk h
  have hn : n ≤ 9 := by
    by_contra hn
    push_neg at hn
    have h1 : k ! ≤ 720 := by
      have := Nat.factorial_le hk
      simpa [Nat.factorial] using this
    have h3 : n ^ 3 = n * n * n := by ring
    have h4 : 10 * 10 * n ≤ n * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul hn hn)
    omega
  revert h
  interval_cases n <;> interval_cases k <;> decide
