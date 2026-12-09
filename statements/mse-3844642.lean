import Mathlib

/-!
# (p + q − 2)/(pq) ≤ 1 − 1/n for p, q ∈ {1, …, n}, pq ≠ 1

The question asks: let `p, q ∈ {1, 2, …, n}` with `pq ≠ 1`; prove that `(p + q − 2)/(pq) ≤ 1 − 1/n`, and that equality holds iff `(p, q) = (1, n)` or `(n, 1)`.
Formalized here with the equality characterization stated for `n ≥ 3`: for `n = 2` the pair `(p, q) = (2, 2)` also gives equality (`2/4 = 1/2`), so the "iff" as posed fails there.

Source: https://math.stackexchange.com/questions/3844642
-/

namespace OMA.S_mse_3844642

theorem main : ∀ n p q : ℕ, 1 ≤ p → p ≤ n → 1 ≤ q → q ≤ n → p * q ≠ 1 → ((p : ℝ) + q - 2) / (p * q) ≤ 1 - 1 / n ∧ (3 ≤ n → (((p : ℝ) + q - 2) / (p * q) = 1 - 1 / n ↔ (p = 1 ∧ q = n) ∨ (p = n ∧ q = 1))) := by
  sorry

end OMA.S_mse_3844642
