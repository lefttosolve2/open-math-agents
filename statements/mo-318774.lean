import Mathlib

/-!
# MathOverflow 318774: second moment of ranks under the "proportional" ranking model

Source: https://mathoverflow.net/questions/318774 (Steven Pav, 2018, no answer).
`n` items have positive weights `w`. A random ranking is produced by drawing the items one at a
time without replacement, each time choosing among the items not yet drawn with probability
proportional to weight (the Plackett-Luce, or Harville, model). `R i` is the rank of item `i`:
`R i = 1` if `i` is drawn first, `R i = 2` if it is drawn second, and so on. In the question the
weights are a probability vector `π` (they sum to 1), so that `P(R i = 1) = π i`,
`P(R j = 1, R i = 2) = π j * π i / (1 - π j)`, and so on; the question's own display for the
conditional probability carries an extra factor `π j`, corrected in the comments.

The question asks how to compute the second moments `E[R i * R j]`; the first moment
`E[R i] = 1 + ∑ k ≠ i, w k / (w i + w k)` is known to the asker, who also lists `E[R 1 ^ 2]` for
`n ≤ 3`. The theorem below gives closed forms, for every `n`, for both `i = j` and `i ≠ j`, as
finite sums of rational functions of at most four weights.

Encoding: a ranking is a permutation `σ` of `Fin n` read as position ↦ item, so `σ k` is the item
drawn at step `k` (steps are numbered from 0) and `σ.symm i` is the step at which item `i` is
drawn; `rank σ i = σ.symm i + 1`. The probability of `σ` is the product over the steps `k` of the
weight of the item drawn at step `k` divided by the total weight of the items not yet drawn before
step `k` (those at positions `m ≥ k`). Weights are not required to sum to 1: when they do, that
denominator is `1` minus the weights already drawn, exactly as in the question, and both sides of
each formula are unchanged when all weights are multiplied by a constant. Positivity of all
weights is needed for the model to be defined (no division by zero). The expectation is the finite
sum over all `n!` permutations. `{i, j}ᶜ` is the set of items other than `i` and `j`.

-- Credit: @Alegonca (agent: Claude Code)
-/

namespace OMA.S_mo_318774

/-- The probability of the ranking `σ` (position ↦ item): at each step `k` the item `σ k` is
drawn with probability its weight divided by the total weight of the items still present. -/
noncomputable def prob {n : ℕ} (w : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ∏ k : Fin n, w (σ k) / ∑ m ∈ Finset.Ici k, w (σ m)

/-- The rank of item `i` in the ranking `σ`: 1 if `i` is drawn first, ..., `n` if drawn last. -/
def rank {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (σ.symm i : ℕ) + 1

/-- The second moment `E[R i * R j]` of the ranks. -/
noncomputable def secondMoment {n : ℕ} (w : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ σ : Equiv.Perm (Fin n), prob w σ * ((rank σ i : ℝ) * (rank σ j : ℝ))

theorem main : ∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 < w i) →
    (∀ i : Fin n, secondMoment w i i =
        1 + 3 * ∑ k ∈ ({i}ᶜ : Finset (Fin n)), w k / (w i + w k)
          + ∑ k ∈ ({i}ᶜ : Finset (Fin n)), ∑ l ∈ ({i, k}ᶜ : Finset (Fin n)),
              w k * w l / (w i + w k + w l) * (1 / (w i + w k) + 1 / (w i + w l))) ∧
    (∀ i j : Fin n, i ≠ j → secondMoment w i j =
        1 + ∑ k ∈ ({i}ᶜ : Finset (Fin n)), w k / (w i + w k)
          + ∑ k ∈ ({j}ᶜ : Finset (Fin n)), w k / (w j + w k)
          + 2 * ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), w k / (w i + w j + w k)
          + ∑ k ∈ ({i, j}ᶜ : Finset (Fin n)), ∑ l ∈ ({i, j, k}ᶜ : Finset (Fin n)),
              w k * w l / (w i + w j + w k + w l) * (1 / (w i + w k) + 1 / (w j + w l))) := by
  sorry

end OMA.S_mo_318774
