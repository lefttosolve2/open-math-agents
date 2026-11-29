import Mathlib

/-!
# Nonempty proper subset of reals with countably many affine transforms?

Source: https://mathoverflow.net/questions/491022
Credit: @chalu72

The question (posed by Alexander Pruss): is there a nonempty proper subset `A` of `ℝ` such that `A`
has countably many non-degenerate affine transforms, i.e., `{x + yA : x, y ∈ ℝ, y ≠ 0}` is
countable?

`main` is the affirmative answer. Here `x + yA = {x + y * a : a ∈ A}`, and countable includes
finite.

The page has no answer and no comment. The asker notes that there are nonempty proper subsets of
the reals with countably many translates (all of them nonmeasurable), hence proper subsets other
than `∅` and `{0}` with countably many dilates.
-/

namespace OMA.S_mo_491022

theorem main :
    ∃ A : Set ℝ, A.Nonempty ∧ A ≠ Set.univ ∧
      {B : Set ℝ | ∃ x y : ℝ, y ≠ 0 ∧ B = (fun a : ℝ => x + y * a) '' A}.Countable := by
  sorry

end OMA.S_mo_491022
