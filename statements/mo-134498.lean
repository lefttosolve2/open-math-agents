import Mathlib

/-!
# Failure of the divergence conclusion without monotonicity

MathOverflow question 134498, Khintchine theorem - necessity of monotonicity
in divergence condition.
https://mathoverflow.net/questions/134498

There is a nonnegative approximation radius with divergent sum of the
denominator-weighted radii and a Lebesgue-null set of infinitely approximable
real points. Numerator and denominator need not be coprime.
The approximation condition is invariant under integer translations.
-/

namespace OMA.S_mo_134498

open Set MeasureTheory

def infinitelyApproximable (φ : ℕ → ℝ) (x : ℝ) : Prop :=
  {q : ℕ | 0 < q ∧ ∃ p : ℤ, |x - (p : ℝ) / q| < φ q}.Infinite

theorem main :
    ∃ φ : ℕ → ℝ, (∀ q, 0 ≤ φ q) ∧ ¬ Summable (fun q : ℕ => (q : ℝ) * φ q) ∧
      volume {x : ℝ | infinitelyApproximable φ x} = 0 := by
  sorry

end OMA.S_mo_134498
