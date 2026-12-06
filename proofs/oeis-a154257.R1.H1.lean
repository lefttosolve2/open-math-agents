import OMAReductions.R_oeis_a154257_R1

set_option maxHeartbeats 0 in
open OMA.S_oeis_a154257 in
theorem OMA.solution : OMA.R_oeis_a154257_R1.H1 := by
  have : ∀ n < 301, 5 ≤ n → ∃ s < 14, ∃ t < 14, (n - Nat.fib s - Nat.fib t).Prime ∧ Odd (n - Nat.fib s - Nat.fib t) ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ n - Nat.fib s - Nat.fib t + Nat.fib s + Nat.fib t = n := by
    decide +kernel
  intro n hn h
  obtain ⟨s, -, t, -, e⟩ := this n (by omega) h
  exact ⟨_, s, t, e⟩
