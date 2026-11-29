import Mathlib

/-!
# Pattern avoidance in poset permutations: `Av_P({1}{1,2}{2}) ≤ Av_P({1}{2}{1,2})`

Source: https://mathoverflow.net/questions/212683
Credit: @rynkatze (formalization written with Claude Code, model claude-opus-5-5)

The question (Sam Hopkins). A permutation of an `n`-element poset `P` is a list `σ = (σ_1, ..., σ_n)`
of the elements of `P`. It contains a pattern `π = (π_1, ..., π_k)` on a `k`-element poset `Q` if some
subsequence `σ_{i_1}, ..., σ_{i_k}` (with `i_1 < ... < i_k`) is order-isomorphic to `π`, that is,
`σ_{i_r} < σ_{i_s}` if and only if `π_r < π_s` for all `r, s`; otherwise `σ` avoids `π`. `Av_P(π)` is the
number of permutations of `P` avoiding `π`. Question: is
`Av_P({1}{1,2}{2}) ≤ Av_P({1}{2}{1,2})` for every finite poset `P`, where `{1}, {2}, {1,2}` are ordered
by inclusion? The question records that this holds for all posets with at most seven elements, and
an edit (November 2026) links a one-page affirmative proof that the asker has not verified.

Conventions.
* `P` is a finite type with a partial order; a permutation of `P` is a bijection
  `σ : Fin (card P) ≃ P` (position `↦` element).
* In `{1}{1,2}{2}` the relations are `π_1 < π_2`, `π_3 < π_2`, and `π_1, π_3` incomparable. So `σ`
  contains this pattern if and only if there are positions `i < j < k` with `σ_i < σ_j`, `σ_k < σ_j`,
  and `σ_i, σ_k` incomparable (all other comparisons are then forced). Similarly `σ` contains
  `{1}{2}{1,2}` if and only if there are `i < j < k` with `σ_i < σ_k`, `σ_j < σ_k`, and `σ_i, σ_j`
  incomparable.
* Incomparable means `¬ a ≤ b ∧ ¬ b ≤ a`. Counts are `Nat.card` of the subtypes of avoiders.
-/

namespace OMA.S_mo_212683

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- `σ` contains the pattern `{1}{1,2}{2}`. -/
def ContainsA (σ : Fin (Fintype.card P) ≃ P) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ σ i < σ j ∧ σ k < σ j ∧ ¬ σ i ≤ σ k ∧ ¬ σ k ≤ σ i

/-- `σ` contains the pattern `{1}{2}{1,2}`. -/
def ContainsB (σ : Fin (Fintype.card P) ≃ P) : Prop :=
  ∃ i j k, i < j ∧ j < k ∧ σ i < σ k ∧ σ j < σ k ∧ ¬ σ i ≤ σ j ∧ ¬ σ j ≤ σ i

/-- `Av_P({1}{1,2}{2}) ≤ Av_P({1}{2}{1,2})` for every finite poset `P`. -/
theorem main : ∀ (P : Type) [Fintype P] [PartialOrder P],
    Nat.card {σ : Fin (Fintype.card P) ≃ P // ¬ ContainsA σ} ≤
      Nat.card {σ : Fin (Fintype.card P) ≃ P // ¬ ContainsB σ} := by
  sorry

end OMA.S_mo_212683
