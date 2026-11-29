import OMAStatements.S_oeis_a027089
import Mathlib

/-! # Reduction oeis-a027089.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a027089_R1

open OMA.S_oeis_a027089

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 8 ≤ n → n ≤ 100 → (- ((n : ℤ) + 2) * (244 * (n : ℤ) - 1065) * (a n : ℤ) + 3 * ((n : ℤ) + 1) * (422 * (n : ℤ) - 1703) * (a (n - 1) : ℤ) + 2 * (-359 * (n : ℤ) ^ 2 + 1211 * (n : ℤ) - 1420) * (a (n - 2) : ℤ) + 2 * (-1174 * (n : ℤ) ^ 2 + 6319 * (n : ℤ) - 7410) * (a (n - 3) : ℤ) + (-760 * (n : ℤ) ^ 2 + 2173 * (n : ℤ) + 1616) * (a (n - 4) : ℤ) + (-502 * (n : ℤ) ^ 2 + 2245 * (n : ℤ) - 1123) * (a (n - 5) : ℤ) + 6 * (23 * (n : ℤ) - 67) * ((n : ℤ) - 5) * (a (n - 6) : ℤ) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 8 ≤ n → (- ((n : ℤ) + 2) * (244 * (n : ℤ) - 1065) * (a n : ℤ) + 3 * ((n : ℤ) + 1) * (422 * (n : ℤ) - 1703) * (a (n - 1) : ℤ) + 2 * (-359 * (n : ℤ) ^ 2 + 1211 * (n : ℤ) - 1420) * (a (n - 2) : ℤ) + 2 * (-1174 * (n : ℤ) ^ 2 + 6319 * (n : ℤ) - 7410) * (a (n - 3) : ℤ) + (-760 * (n : ℤ) ^ 2 + 2173 * (n : ℤ) + 1616) * (a (n - 4) : ℤ) + (-502 * (n : ℤ) ^ 2 + 2245 * (n : ℤ) - 1123) * (a (n - 5) : ℤ) + 6 * (23 * (n : ℤ) - 67) * ((n : ℤ) - 5) * (a (n - 6) : ℤ) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a027089.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a027089_R1
