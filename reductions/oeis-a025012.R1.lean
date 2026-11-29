import OMAStatements.S_oeis_a025012
import Mathlib

/-! # Reduction oeis-a025012.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a025012_R1

open OMA.S_oeis_a025012

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 7 ≤ n → n ≤ 100 → (3 * (n : ℤ) * (3 * n - 1) * (3 * n - 2) * a n + (41 * (n : ℤ) ^ 3 - 723 * n ^ 2 + 1132 * n - 456) * a (n - 1) + 7 * (-383 * (n : ℤ) ^ 3 + 2607 * n ^ 2 - 5992 * n + 4608) * a (n - 2) + 49 * (-83 * (n : ℤ) ^ 3 + 1317 * n ^ 2 - 6706 * n + 10512) * a (n - 3) + 343 * (199 * (n : ℤ) ^ 3 - 2487 * n ^ 2 + 10394 * n - 14496) * a (n - 4) + 2401 * ((n : ℤ) - 4) * (43 * n ^ 2 - 437 * n + 1116) * a (n - 5) - 16807 * ((n : ℤ) - 4) * (n - 5) * (5 * n - 24) * a (n - 6) - 117649 * ((n : ℤ) - 5) * (n - 6) * (n - 4) * a (n - 7) = 0)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 7 ≤ n → (3 * (n : ℤ) * (3 * n - 1) * (3 * n - 2) * a n + (41 * (n : ℤ) ^ 3 - 723 * n ^ 2 + 1132 * n - 456) * a (n - 1) + 7 * (-383 * (n : ℤ) ^ 3 + 2607 * n ^ 2 - 5992 * n + 4608) * a (n - 2) + 49 * (-83 * (n : ℤ) ^ 3 + 1317 * n ^ 2 - 6706 * n + 10512) * a (n - 3) + 343 * (199 * (n : ℤ) ^ 3 - 2487 * n ^ 2 + 10394 * n - 14496) * a (n - 4) + 2401 * ((n : ℤ) - 4) * (43 * n ^ 2 - 437 * n + 1116) * a (n - 5) - 16807 * ((n : ℤ) - 4) * (n - 5) * (5 * n - 24) * a (n - 6) - 117649 * ((n : ℤ) - 5) * (n - 6) * (n - 4) * a (n - 7) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a025012.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a025012_R1
