import Mathlib

/-!
# Large sets avoiding infinite geometric progressions

Source: https://arxiv.org/abs/2210.09284
Credit: @crapimge

Question 1 of Burgin, Goldberg, Keleti, MacMahon and Wang, Large sets avoiding infinite arithmetic /
geometric progressions (arXiv:2210.09284, Real Analysis Exchange), is: does every measurable subset of
the real line with positive Lebesgue measure contain a similar copy of an infinite geometric
progression? The paper states the question in the form: is there, for every measurable set of positive
measure, a set of the form {a * q ^ n + b : n = 1, 2, 3, ...} contained in it, for some real a, b, q
with a not zero and q in (0, 1)? The paper does not answer it: it shows that a Lebesgue density point
does not suffice (Theorem 1.1), and that a natural density-type sufficient condition fails for some
positive measure sets. So the question is open.

The statement below asserts the affirmative answer.

Conventions:
* A similar copy of a set S of reals is, in the paper's words, a set of the form a S + b with a, b
  real and a not zero; the geometric progression itself is (a * q ^ n + b) with a not zero and
  q in (0, 1), so q > 0 and q < 1 are kept exactly as in the source (in particular q is not 1 and the
  progression is infinite and non-constant).
* The source indexes the progression from n = 1; here it is indexed from n = 0. This does not change
  the family of sets involved: {a * q ^ n : n >= 1} = {(a * q) * q ^ m : m >= 0} and a * q is again
  nonzero because a is nonzero and q is in (0, 1).
* Positive measure is stated as 0 < MeasureTheory.volume E, the Lebesgue measure on the reals.
-/

namespace OMA.S_arxiv_2210_09284

/-- Every measurable subset of the real line with positive Lebesgue measure contains a similar copy of
an infinite geometric progression. -/
theorem main :
    ∀ E : Set ℝ,
      MeasurableSet E →
        0 < MeasureTheory.volume E →
          ∃ a b q : ℝ, a ≠ 0 ∧ 0 < q ∧ q < 1 ∧ ∀ n : ℕ, a * q ^ n + b ∈ E := by
  sorry

end OMA.S_arxiv_2210_09284
