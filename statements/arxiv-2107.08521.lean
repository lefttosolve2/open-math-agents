import Mathlib

/-!
# Difference kernel of the degree-two half-harmonic map

Bin Deng, Liming Sun, and Juncheng Wei, *Non-degeneracy and quantitative stability
of half-harmonic maps from ℝ to 𝕊*, identity (5.8) of Lemma 5.2.
https://arxiv.org/abs/2107.08521

The two Blaschke factors have zeros at j² + i and −j² + i.
The identity gives the squared difference quotient of their product away from the diagonal.
-/

namespace OMA.S_arxiv_2107_08521

noncomputable def blaschke (j x : ℝ) : ℂ :=
  (((x : ℂ) - (j : ℂ) ^ 2 - Complex.I) / ((x : ℂ) - (j : ℂ) ^ 2 + Complex.I)) *
  (((x : ℂ) + (j : ℂ) ^ 2 - Complex.I) / ((x : ℂ) + (j : ℂ) ^ 2 + Complex.I))

theorem main :
    ∀ (j x y : ℝ) (hxy : x ≠ y),
    ‖blaschke j x - blaschke j y‖ ^ 2 / |x - y| ^ 2 =
      16 * (1 + x * y + j ^ 4) ^ 2 /
        ((1 + (x - j ^ 2) ^ 2) * (1 + (x + j ^ 2) ^ 2) *
          (1 + (y - j ^ 2) ^ 2) * (1 + (y + j ^ 2) ^ 2)) := by
  sorry

end OMA.S_arxiv_2107_08521
