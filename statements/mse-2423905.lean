import Mathlib

/-!
# If p(q − r)x² + q(r − p)x + r(p − q) = 0 has equal roots, then 1/p + 1/r = 2/q

The question: if the roots of `p(q − r)x² + q(r − p)x + r(p − q) = 0` are equal, show `1/p + 1/r = 2/q`. Equal roots is stated as zero discriminant. Added hypotheses: `p, q, r ≠ 0`, so the fractions are defined. Since the coefficients sum to `0`, the discriminant equals `(pq + rq − 2pr)²`.

Source: https://math.stackexchange.com/questions/2423905
-/

namespace OMA.S_mse_2423905

theorem main : ∀ p q r : ℝ, p ≠ 0 → q ≠ 0 → r ≠ 0 → (q * (r - p)) ^ 2 - 4 * (p * (q - r)) * (r * (p - q)) = 0 → 1 / p + 1 / r = 2 / q := by
  sorry

end OMA.S_mse_2423905
