import OMAStatements.S_oeis_a069755
import Mathlib

/-! # Reduction oeis-a069755.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a069755_R1

open OMA.S_oeis_a069755

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 100 → (FrobeniusNumber (f n).toNat {T n, T (n + 1), T (n + 2)})

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 2 ≤ n → (FrobeniusNumber (f n).toNat {T n, T (n + 1), T (n + 2)})

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069755.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a069755_R1
