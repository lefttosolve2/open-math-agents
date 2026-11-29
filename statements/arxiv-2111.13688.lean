import Mathlib

namespace OMA.S_arxiv_2111_13688

/--
Ludovic Rifford, *On the time for a runner to get lonely*, Proposition 10
(https://arxiv.org/abs/2111.13688).

For a fixed number of runners, the Lonely Runner Conjecture is equivalent
to its obstruction form involving arbitrary positive relative speeds.
Here the number of runners is k+1.
-/
theorem main : ∀ (k : ℕ), 1 ≤ k →
    let interval := Set.Icc (1 / ((k : ℝ) + 1)) (1 - 1 / ((k : ℝ) + 1))
    (∀ v : Fin (k + 1) → ℝ, Function.Injective v → ∀ i : Fin (k + 1),
      ∃ t : ℝ, 0 < t ∧
        ∀ j : Fin (k + 1), j ≠ i →
          |Int.fract (t * v j) - Int.fract (t * v i)| ∈ interval) ↔
    (∀ w : Fin k → ℝ, (∀ j, 0 < w j) →
      ∃ t : ℝ, 0 < t ∧ ∀ j, Int.fract (t * w j) ∈ interval) := by sorry

end OMA.S_arxiv_2111_13688
