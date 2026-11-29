import OMAStatements.S_oeis_a005115
import Mathlib

/-! # Reduction oeis-a005115.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a005115_R1

open OMA.S_oeis_a005115

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≤ 100 → (∃ a d : ℕ, 0 < d ∧ a + (n - 1) * d ≤ n.factorial + 1 ∧ ∀ i : Fin n, (a + (i : ℕ) * d).Prime)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 3 ≤ n → (∃ a d : ℕ, 0 < d ∧ a + (n - 1) * d ≤ n.factorial + 1 ∧ ∀ i : Fin n, (a + (i : ℕ) * d).Prime)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005115.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a005115_R1
