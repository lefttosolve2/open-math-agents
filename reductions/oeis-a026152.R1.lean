import OMAStatements.S_oeis_a026152
import Mathlib

/-! # Reduction oeis-a026152.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a026152_R1

open OMA.S_oeis_a026152

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 6 ≤ n → n ≤ 100 → (-((n : ℤ) + 7) * (31 * (n : ℤ) - 87) * (a n : ℤ) + (164 * (n : ℤ) ^ 2 + 313 * (n : ℤ) - 2115) * (a (n - 1) : ℤ) + (-182 * (n : ℤ) ^ 2 + 229 * (n : ℤ) + 891) * (a (n - 2) : ℤ) + (-164 * (n : ℤ) ^ 2 + 59 * (n : ℤ) + 519) * (a (n - 3) : ℤ) + 3 * (71 * (n : ℤ) - 104) * ((n : ℤ) - 3) * (a (n - 4) : ℤ) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 6 ≤ n → (-((n : ℤ) + 7) * (31 * (n : ℤ) - 87) * (a n : ℤ) + (164 * (n : ℤ) ^ 2 + 313 * (n : ℤ) - 2115) * (a (n - 1) : ℤ) + (-182 * (n : ℤ) ^ 2 + 229 * (n : ℤ) + 891) * (a (n - 2) : ℤ) + (-164 * (n : ℤ) ^ 2 + 59 * (n : ℤ) + 519) * (a (n - 3) : ℤ) + 3 * (71 * (n : ℤ) - 104) * ((n : ℤ) - 3) * (a (n - 4) : ℤ) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a026152.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a026152_R1
