import OMAStatements.S_oeis_a081352
import Mathlib

/-! # Reduction oeis-a081352.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a081352_R1

open OMA.S_oeis_a081352

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 4≤n → n ≤ 100 → ((∀ D : ℕ, 0 < D → (preserves n D ↔ threshold n ≤ D)) ∧ IsLeast {D : ℕ | 0 < D ∧ preserves n D} (threshold n) ∧ (threshold n : ℤ) = ((n-3:ℕ)+1:ℤ)*((n-3:ℕ)+2:ℤ)-(-1:ℤ)^(n-3))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 4≤n → ((∀ D : ℕ, 0 < D → (preserves n D ↔ threshold n ≤ D)) ∧ IsLeast {D : ℕ | 0 < D ∧ preserves n D} (threshold n) ∧ (threshold n : ℤ) = ((n-3:ℕ)+1:ℤ)*((n-3:ℕ)+2:ℤ)-(-1:ℤ)^(n-3))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a081352.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a081352_R1
