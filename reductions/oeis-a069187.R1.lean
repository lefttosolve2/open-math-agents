import OMAStatements.S_oeis_a069187
import Mathlib

/-! # Reduction oeis-a069187.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a069187_R1

open OMA.S_oeis_a069187

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 100 → (((∃ m d : ℕ, Squarefree d ∧ n = m^2*d ∧ d = (n-1).sqrt+1) ↔ ∃ m : ℕ, 0 < m ∧ Squarefree (m^2+1) ∧ n = m^2*(m^2+1)))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 0 < n → (((∃ m d : ℕ, Squarefree d ∧ n = m^2*d ∧ d = (n-1).sqrt+1) ↔ ∃ m : ℕ, 0 < m ∧ Squarefree (m^2+1) ∧ n = m^2*(m^2+1)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069187.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a069187_R1
