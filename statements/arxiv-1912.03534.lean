import Mathlib

/-!
# Pointwise maximal bound by square blocks and first differences

Ravshan Ashurov, *Generalized localization for spherical partial sums of the multiple
Fourier series and integrals*, Section 4, Auxiliary assertions, the bound labeled W2
in the TeX source.
https://arxiv.org/abs/1912.03534

The proof applies the finite telescoping identity to the convolution values at a
fixed point. We state the resulting bound for the underlying sequence, with the
successive differences and square blocks used in the paper. Extended nonnegative
reals express the inequality even when a sum on the right is infinite.
-/

namespace OMA.S_arxiv_1912_03534

open scoped ENNReal

def firstDifference (F : ℕ → ℂ) (j : ℕ) : ℂ := F (j + 1) - F j

noncomputable def magnitude (z : ℂ) : ℝ≥0∞ := (‖z‖₊ : ℝ≥0∞)

theorem main :
    ∀ F : ℕ → ℂ, F 0 = 0 →
      (⨆ q : {q : ℕ // 0 < q}, magnitude (F q) ^ 2) ≤
        (∑' j : ℕ, magnitude (firstDifference F j) ^ 2) +
          2 * ∑' k : ℕ, ∑ p : Fin (2 * k + 1),
            magnitude (firstDifference F (k ^ 2 + p)) * magnitude (F (k ^ 2 + p)) := by
  sorry

end OMA.S_arxiv_1912_03534
