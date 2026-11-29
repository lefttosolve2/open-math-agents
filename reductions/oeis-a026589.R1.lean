import OMAStatements.S_oeis_a026589
import Mathlib

/-! # Reduction oeis-a026589.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a026589_R1

open OMA.S_oeis_a026589

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 9 ≤ n → n ≤ 100 → (-((n : ℤ) + 4) * (65 * (n : ℤ) - 269) * (a n : ℤ) + (-65 * (n : ℤ) ^ 2 + 140 * (n : ℤ) + 1933) * (a (n - 1) : ℤ) + (809 * (n : ℤ) ^ 2 - 2431 * (n : ℤ) - 4514) * (a (n - 2) : ℤ) + (-123 * (n : ℤ) ^ 2 + 2496 * (n : ℤ) - 205) * (a (n - 3) : ℤ) + 2 * (-726 * (n : ℤ) ^ 2 + 3737 * (n : ℤ) - 4395) * (a (n - 4) : ℤ) + 8 * (56 * (n : ℤ) - 215) * (2 * (n : ℤ) - 9) * (a (n - 5) : ℤ) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 9 ≤ n → (-((n : ℤ) + 4) * (65 * (n : ℤ) - 269) * (a n : ℤ) + (-65 * (n : ℤ) ^ 2 + 140 * (n : ℤ) + 1933) * (a (n - 1) : ℤ) + (809 * (n : ℤ) ^ 2 - 2431 * (n : ℤ) - 4514) * (a (n - 2) : ℤ) + (-123 * (n : ℤ) ^ 2 + 2496 * (n : ℤ) - 205) * (a (n - 3) : ℤ) + 2 * (-726 * (n : ℤ) ^ 2 + 3737 * (n : ℤ) - 4395) * (a (n - 4) : ℤ) + 8 * (56 * (n : ℤ) - 215) * (2 * (n : ℤ) - 9) * (a (n - 5) : ℤ) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a026589.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a026589_R1
