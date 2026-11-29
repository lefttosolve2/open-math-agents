import OMAStatements.S_oeis_a015126
import Mathlib

/-! # Reduction oeis-a015126.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a015126_R1

open OMA.S_oeis_a015126

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, Odd n → n ≤ 100 → (Odd (aSeq n))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → Odd n → (Odd (aSeq n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a015126.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a015126_R1
