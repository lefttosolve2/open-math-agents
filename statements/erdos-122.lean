import Mathlib

/-!
# Erdős Problem 122

Source: https://www.erdosproblems.com/122
Credit: @HyperRamzey

The source asks: for which number-theoretic functions `f` is it true that, for every
`F(n)` with `F(n)/f(n) → 0` for almost all `n`, there are infinitely many `x` such that
`#{n ∈ ℕ : n + f(n) ∈ (x, x + F(x))} / F(x) → ∞`?

Erdős reports that he, Pomerance and Sárközy can prove the claim for `f = τ` (the divisor
function) and for `f = ω` (the number of distinct prime divisors); Erdős states that it
'probably fails' for `f = φ` (Euler's totient) and for `f = σ` (the sum of divisors). This
file states the open half of that report: the counting property fails for Euler's totient
`φ`.

Reading conventions. The source fixes none of these, so the standard ones are used and
recorded here. Two corrections to the source's literal wording are adopted; both are
recorded on the problem's forum (comments #5057, #5061, #8063) and in the erdosproblems.ai
E0122 entry (its modified statement): the width `F` is required to tend to infinity, and
`almost all n` is read in the density sense, not as eventual convergence.
* All functions are `ℕ → ℕ`; the counting variable `x` ranges over `ℕ`.
* `F(n)/f(n) → 0` for almost all `n` is read as: for every `ε > 0`, the set of `n` with
  `ε * f(n) < F(n)` has asymptotic density zero (`DensityZero`).
* Interval widths `F(n)` are positive and tend to infinity (`Tendsto F atTop atTop`).
* `there are infinitely many x such that count / F(x) → ∞` is read as: for every real
  bound `B`, the normalized count exceeds `B` for infinitely many `x` (equivalently the
  limit superior of the normalized count is infinite). Its failure is: some bound is not
  exceeded for all sufficiently large `x`.
-/

namespace OMA.S_erdos_122

open Filter
open scoped Topology

/-- A set of natural numbers has asymptotic density zero: the proportion of its elements
below `N` tends to zero as `N → ∞`. -/
noncomputable def DensityZero (s : Set ℕ) : Prop := by
  classical
  exact Tendsto (fun N : ℕ =>
    (((Finset.range N).filter (fun n => n ∈ s)).card : ℝ) / (N : ℝ)) atTop (𝓝 0)

/-- The normalized count `#{n ∈ ℕ : n + f(n) ∈ (x, x + F(x))} / F(x)` of Erdős 122. -/
noncomputable def normalizedCount (f F : ℕ → ℕ) (x : ℕ) : ℝ :=
  (Nat.card {n : ℕ // n + f n ∈ Set.Ioo x (x + F x)} : ℝ) / (F x : ℝ)

/-- The counting property of Erdős 122 for a number-theoretic function `f`: for every
positive width function `F` tending to infinity with `F(n)/f(n) → 0` for almost all `n`
(in the density-zero sense recorded above), the normalized count exceeds every bound at
infinitely many `x`. -/
def HasErdosProperty (f : ℕ → ℕ) : Prop :=
  ∀ F : ℕ → ℕ, (∀ n, 0 < F n) → Tendsto F atTop atTop →
    (∀ ε : ℝ, 0 < ε → DensityZero {n : ℕ | ε * (f n : ℝ) < (F n : ℝ)}) →
      ∀ B : ℝ, ∃ᶠ x in atTop, B < normalizedCount f F x

/-- Erdős reports that the property 'probably fails' for Euler's totient `φ`; this is
the open claim of Erdős 122 for `f = φ` (the statement for `σ` has the same shape). -/
theorem main : ¬ HasErdosProperty Nat.totient := by
  sorry

end OMA.S_erdos_122
