import OMAReductions.R_oeis_a007531_R1

-- Step oeis-a007531.R1.H1: hypothesis H1 of reduction oeis-a007531.R1
-- k <= 6 gives k! <= 720 hence n <= 9; then finite case check.

open Nat in
theorem OMA.solution : OMA.R_oeis_a007531_R1.H1 := by
  show ∀ n k : ℕ, k ≤ 6 → n ^ 3 - n = k ! → n ∈ ({2, 3, 5, 9} : Finset ℕ)
  intro n k hk h
  have hn : n ≤ 9 := by
    by_contra hc
    push Not at hc
    have : k ! ≤ 720 := by interval_cases k <;> decide
    have h3 : 10 * 10 * n ≤ n ^ 3 := by
      have : 10 * 10 ≤ n * n := Nat.mul_le_mul hc hc
      calc 10 * 10 * n ≤ n * n * n := Nat.mul_le_mul_right n this
        _ = n ^ 3 := by ring
    omega
  interval_cases k <;> interval_cases n <;> simp_all [Nat.factorial]
