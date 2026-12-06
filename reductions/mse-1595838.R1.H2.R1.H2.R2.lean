import OMAReductions.R_mse_1595838_R1_H2_R1

-- Credit: @thesky1231
/-!
# An index-only collision window for Fibonacci totients

H1 bounds the distance between two equal totients using only the larger
index. In particular it requires no prime factorization of a Fibonacci number.
The remaining H2 concerns a doubly logarithmic window about the diagonal.
-/

namespace OMA.R_mse_1595838_R1_H2_R1_H2_R2

/-- An upper bound for the index gap at a totient collision. -/
def H1 : Prop := ∀ n m : ℕ, 0 < n → n ≤ m →
  (Nat.fib n).totient = (Nat.fib m).totient →
  m - n ≤ 2 * Nat.log 2 (6 * (Nat.log 2 m + 1) * (Nat.log 2 m + 2)) + 1

/-- The distinctness problem restricted to the explicit collision window. -/
def H2 : Prop := ∀ n m : ℕ, 8 < n → n < m → m ≤ 2 * n → ¬ n ∣ m →
  m - n ≤ 2 * Nat.log 2 (6 * (Nat.log 2 m + 1) * (Nat.log 2 m + 2)) + 1 →
  (Nat.fib n).totient ≠ (Nat.fib m).totient

theorem main : H1 → H2 → OMA.R_mse_1595838_R1_H2_R1.H2 := by
  intro window near n m hn hnm hm hd eq
  exact near n m hn hnm hm hd (window n m (by omega) hnm.le eq) eq

end OMA.R_mse_1595838_R1_H2_R1_H2_R2
