import Mathlib

namespace OMA.S_mo_489184

/-!
MathOverflow 489184: A formula for Apéry numbers
https://mathoverflow.net/questions/489184

For every natural number `n`, the Apéry number `a_n = ∑ k, C(n, k)² C(n + k, k)²`
equals `∑ i, ∑ j, C(n, i)² C(n, j)² C(i + j, i)`.
-/

theorem main :
    ∀ n : ℕ,
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k) ^ 2 * (Nat.choose (n + k) k) ^ 2 =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n i) ^ 2 * (Nat.choose n j) ^ 2 * Nat.choose (i + j) i := by
  sorry

end OMA.S_mo_489184
