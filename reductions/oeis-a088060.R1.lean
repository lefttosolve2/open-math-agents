import OMAStatements.S_oeis_a088060
import Mathlib

namespace OMA.R_oeis_a088060_R1

open OMA.S_oeis_a088060

/-- Only finitely many index pairs 1 ≤ m < k make F(m) + F(k) a perfect square. -/
def H1 : Prop :=
  {p : ℕ × ℕ | 1 ≤ p.1 ∧ p.1 < p.2 ∧ IsSquare (Nat.fib p.1 + Nat.fib p.2)}.Finite

/-- A strict inequality of Fibonacci numbers forces a strict inequality of indices. -/
def H2 : Prop := ∀ m k : ℕ, Nat.fib m < Nat.fib k → m < k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088060.main := by
  intro h1 h2
  apply (h1.image Prod.fst).subset
  rintro m ⟨hm, k, hlt, hsq⟩
  exact ⟨(m, k), ⟨hm, h2 m k hlt, hsq⟩, rfl⟩

end OMA.R_oeis_a088060_R1
