import Mathlib

/-!
# The Perron eigenvalue as the growth factor of a branching-process mean

MathOverflow 128285, growth-factor interpretation in answer 128320.
https://mathoverflow.net/a/128320

The row vector w n records the expected numbers of each type at generation n.
The expected population weighted by the positive right Perron vector grows
by a factor of λ each generation. The unweighted expected population is
bounded above and below by positive constant multiples of λ to the n.
-/

namespace OMA.S_mo_128285

open Matrix

theorem main : ∀ {ι : Type} [Fintype ι]
    (M : Matrix ι ι ℝ) (v : ι → ℝ) (r : ℝ) (w : ℕ → ι → ℝ),
    (∀ i j, 0 ≤ M i j) → (∀ i, 0 < v i) → 0 < r →
    M *ᵥ v = r • v →
    (∀ i, 0 ≤ w 0 i) → (∃ i, 0 < w 0 i) →
    (∀ n, w (n + 1) = w n ᵥ* M) →
    (∀ n, w n ⬝ᵥ v = r ^ n * (w 0 ⬝ᵥ v)) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n,
        c * r ^ n ≤ ∑ i, w n i ∧ ∑ i, w n i ≤ C * r ^ n := by
  sorry

end OMA.S_mo_128285
