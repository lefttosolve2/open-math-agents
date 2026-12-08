import Mathlib

/-!
# Find a minimum entropy code for a simple gibbs random field.

Source: https://mathoverflow.net/questions/111568
Credit: @bufoproover

A minimum entropy code for a discrete random variable `X` is a one-to-one
map `m` from its possible outcomes to binary words of length `N` that
minimizes `−∑ᵢ pᵢ log pᵢ − ∑ᵢ qᵢ log qᵢ`. Here `pᵢ` is the probability
that bit `i` of `m(X)` is 1, namely `∑ₓ Pr(X = x) m(x)ᵢ`, and
`qᵢ = 1 − pᵢ`. The sums over bits run over all `N` positions. We use
natural logarithms and the convention `0 log 0 = 0`.

Let `N` be any positive integer and `T` any positive real temperature.
The states are all binary configurations `(s₁, …, sₙ)` on a ring.
The weight of a state is `exp(−∑ᵢ (sᵢ sᵢ₊₁ + sᵢ sᵢ₋₁) / T)`, where
the sum runs from `1` to `N`, the successor of `N` is `1`, and the
predecessor of `1` is `N`. Both terms are counted even when the neighbor
indices coincide. The probability of a state is its weight divided by
the sum of the weights of all states.

In Lean, `Fin N` indexes positions from `0` to `N − 1`, with addition
and subtraction modulo `N`, and `false` and `true` represent 0 and 1.
Every state has positive probability, and the state space and codeword
space are the same finite set, so a one-to-one code is a permutation.

Find a code whose objective is no larger than that of any other code.
Any global minimizer counts as a solution.
-/

namespace OMA.S_mo_111568

open scoped BigOperators

abbrev Configuration (N : ℕ) := Fin N → Bool

noncomputable def gibbsWeight {N : ℕ} [NeZero N] (T : ℝ)
    (s : Configuration N) : ℝ :=
  let b (i : Fin N) : ℝ := (s i).toNat
  Real.exp (-(∑ i : Fin N, (b i * b (i + 1) + b i * b (i - 1))) / T)

noncomputable def gibbsMass {N : ℕ} [NeZero N] (T : ℝ)
    (s : Configuration N) : ℝ :=
  gibbsWeight T s / (∑ x : Configuration N, gibbsWeight T x)

noncomputable def bitOneProb {N : ℕ} [NeZero N] (T : ℝ)
    (m : Equiv.Perm (Configuration N)) (i : Fin N) : ℝ :=
  ∑ s : Configuration N, gibbsMass T s * ((m s i).toNat : ℝ)

noncomputable def codeEntropy {N : ℕ} [NeZero N] (T : ℝ)
    (m : Equiv.Perm (Configuration N)) : ℝ :=
  ∑ i : Fin N, Real.binEntropy (bitOneProb T m i)

theorem main :
    ∀ (N : ℕ) [NeZero N] (T : ℝ), 0 < T →
      ∃ m : Equiv.Perm (Configuration N),
        ∀ c : Equiv.Perm (Configuration N), codeEntropy T m ≤ codeEntropy T c := by
  sorry

end OMA.S_mo_111568
