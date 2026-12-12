import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_R1
import Mathlib
namespace OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H2_R1
def H1 : Prop := {n : ℕ | n.fib.Prime}.Infinite → {n : ℕ | (∃ m : ℕ, m.fib = n) ∧ n.Prime}.Infinite
def H2 : Prop := {n : ℕ | (∃ m : ℕ, m.fib = n) ∧ n.Prime}.Infinite → {n : ℕ | n.fib.Prime}.Infinite
theorem main : H1 → H2 → OMA.R_FibonacciPrimes_fib_primes_infinite_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩
end OMA.R_FibonacciPrimes_fib_primes_infinite_R1_H2_R1
