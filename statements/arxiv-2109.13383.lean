import Mathlib

/-!
# The finite reciprocal sums of Sylvester's sequence

Louis Esser, Burt Totaro, and Chengxi Wang,
*Varieties of general type with doubly exponential asymptotics*,
the displayed reciprocal-sum identity at the start of Section 3.
https://arxiv.org/abs/2109.13383

The sum of the first m reciprocals is one minus the reciprocal of the next
term decreased by one. Equivalently, its deficit from one is the reciprocal
of the product of the first m terms.
-/

namespace OMA.S_arxiv_2109_13383

def sylvester : ℕ → ℕ
  | 0 => 2
  | m + 1 => sylvester m * (sylvester m - 1) + 1

theorem main : ∀ m : ℕ,
    (∑ j ∈ Finset.range m, 1 / (sylvester j : ℚ)) = 1 - 1 / ((sylvester m : ℚ) - 1) ∧
    (∑ j ∈ Finset.range m, 1 / (sylvester j : ℚ)) =
      1 - 1 / (∏ j ∈ Finset.range m, (sylvester j : ℚ)) := by
  sorry

end OMA.S_arxiv_2109_13383
