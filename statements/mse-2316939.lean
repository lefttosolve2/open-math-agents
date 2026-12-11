import Mathlib

/-!
# With S(n) = ∑_{k ≤ n} ⌊k/2⌋, xy = S(x + y) − S(x − y) for x > y

The question: let `aₙ = n/2` for even `n` and `(n − 1)/2` for odd `n` (that is, `aₙ = ⌊n/2⌋`, written `k / 2` in `ℕ`), and `S(n) = a₀ + a₁ + ⋯ + aₙ`. Prove that for natural numbers `x > y`, `xy = S(x + y) − S(x − y)`. Writing `x = y + d + 1`, induction on `y` gives `S(2y + d + 1) = S(d + 1) + (y + d + 1)y`, using `⌊m/2⌋ + ⌊(m + 1)/2⌋ = m`.

Source: https://math.stackexchange.com/questions/2316939
-/

namespace OMA.S_mse_2316939

theorem main : ∀ x y : ℕ, y < x → x * y = (∑ k ∈ Finset.range (x + y + 1), k / 2) - ∑ k ∈ Finset.range (x - y + 1), k / 2 := by
  sorry

end OMA.S_mse_2316939
