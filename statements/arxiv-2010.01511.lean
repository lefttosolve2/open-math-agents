import Mathlib

/-!
# Conjugates of non-unit Pisot numbers

Source: https://arxiv.org/abs/2010.01511, Theorem 2.3 (Kevin G. Hare and Nikita Sidorov,
"Conjugates of Pisot numbers")

Let m ≥ 1 and let q ∈ (m, m+1) be a Pisot number, that is, a real algebraic integer all of whose
other conjugates (the other complex roots of its minimal polynomial) have modulus less than 1.
Suppose q is not a unit, i.e. its norm ± (minimal polynomial at 0) is not ±1. Then every
conjugate q' of q satisfies |q'| ≥ 2/(m+1). In particular Conjecture 1.1 of the paper holds
for q: |q'| ≥ (√5 - 1)/2 when m = 1, and |q'| ≥ (m + 1 - √(m² + 2m - 3))/2 when m ≥ 3.
-/

namespace OMA.S_arxiv_2010_01511

theorem main : ∀ (m : ℕ) (q : ℝ), 1 ≤ m → (m : ℝ) < q → q < m + 1 → IsIntegral ℤ q →
    (∀ z ∈ (minpoly ℤ q).aroots ℂ, z ≠ (q : ℂ) → ‖z‖ < 1) →
    ¬ IsUnit ((minpoly ℤ q).coeff 0) →
    ∀ z ∈ (minpoly ℤ q).aroots ℂ,
      2 / ((m : ℝ) + 1) ≤ ‖z‖ ∧
      (m = 1 → (Real.sqrt 5 - 1) / 2 ≤ ‖z‖) ∧
      (3 ≤ m → ((m : ℝ) + 1 - Real.sqrt ((m : ℝ) ^ 2 + 2 * m - 3)) / 2 ≤ ‖z‖) := by
  sorry

end OMA.S_arxiv_2010_01511
