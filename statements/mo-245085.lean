import Mathlib

/-!
# When is a given polynomial a square of another polynomial?

Source: https://mathoverflow.net/questions/245085

Let `k` be a field of characteristic `p > 0`, `n > 2`, and `b ∈ k` with `b ≠ 0, 1, -1`.
The question asks to show that
`f(x) = 1 - x + 2b x^n - 2b x^{n+1} - b² x^{2n-1} + 2b² x^{2n} - b² x^{2n+1}
        - 2b x^{3n-1} + 2b x^{3n} - x^{4n-1} + x^{4n}`
is not the square of a polynomial in `k[x]`. In the asker's setting `k = 𝔽_p` and
`n = (p^m + 1)/2` with `m ≥ 1`, and the asker allows this extra assumption to be used.

`main` states the claim under that assumption, written as `2 n = p^m + 1`, for every field
`k` of characteristic `p` (in particular for `k = 𝔽_p`).
-/

open Polynomial

namespace OMA.S_mo_245085

theorem main : ∀ (p m n : ℕ) (k : Type) [Field k] [CharP k p], p.Prime → 1 ≤ m →
    2 * n = p ^ m + 1 → 2 < n → ∀ b : k, b ≠ 0 → b ≠ 1 → b ≠ -1 →
    ¬ ∃ g : k[X], (1 - X + C (2 * b) * X ^ n - C (2 * b) * X ^ (n + 1) - C (b ^ 2) * X ^ (2 * n - 1)
      + C (2 * b ^ 2) * X ^ (2 * n) - C (b ^ 2) * X ^ (2 * n + 1) - C (2 * b) * X ^ (3 * n - 1)
      + C (2 * b) * X ^ (3 * n) - X ^ (4 * n - 1) + X ^ (4 * n)) = g ^ 2 := by
  sorry

end OMA.S_mo_245085
