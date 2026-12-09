import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R2
import Mathlib

/-!
# Step `Collatz…R3.H1.R3.H1.R2.H1.R1`: split at the powers of three

`H1` of that reduction is a pure arithmetic inequality (no Collatz content in it):

    ∀ f d k₀, Monotone f → 0 < d →
      (∀ k, k₀ ≤ k → 3^k ≤ d * f (3^k)) → ∀ X, 3^k₀ ≤ X → X ≤ 3 * d * f X

The split is by **whether `X` is itself a power of three**, and it is the natural case distinction for this
inequality: the hypothesis is only ever stated at the points `3^k`, so a proof must bridge from those points to
an arbitrary `X ≥ 3^k₀` in one of exactly two ways.

* `H1` — `X = 3^k` with `k₀ ≤ k`: the hypothesis applies **directly**, and the conclusion is immediate from
  `3^k ≤ d * f (3^k)`.
* `H2` — `X` is not such a power: one must first pass to the enclosing power `3^k ≤ X < 3^(k+1)` and use
  monotonicity of `f` together with `X < 3^(k+1) = 3 · 3^k`, which is where the constant `3` in the conclusion
  comes from.

The two branches need different arguments, and the case is exhaustive and decidable (classically). `main`
supplies it by `by_cases`.
-/

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R3.H1.R2.H1.R1 of step
-- CollatzConjecture.collatz_conjecture.R3.H1.R3.H1.R2.H1
-- Credit: @thread3d

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R2_H1_R1

open Classical

/-- The case where `X` is exactly a power of three in range. -/
def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (d k₀ : ℕ),
    Monotone f → 0 < d →
    (∀ k : ℕ, k₀ ≤ k → 3 ^ k ≤ d * f (3 ^ k)) →
    ∀ X : ℕ, 3 ^ k₀ ≤ X → (∃ k : ℕ, k₀ ≤ k ∧ X = 3 ^ k) → X ≤ 3 * d * f X

/-- The case where `X` lies strictly between consecutive powers of three. -/
def H2 : Prop :=
  ∀ (f : ℕ → ℕ) (d k₀ : ℕ),
    Monotone f → 0 < d →
    (∀ k : ℕ, k₀ ≤ k → 3 ^ k ≤ d * f (3 ^ k)) →
    ∀ X : ℕ, 3 ^ k₀ ≤ X → ¬ (∃ k : ℕ, k₀ ≤ k ∧ X = 3 ^ k) → X ≤ 3 * d * f X

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R2.H1 := by
  intro h1 h2 f d k₀ hmon hd hbound X hX
  by_cases hpow : ∃ k : ℕ, k₀ ≤ k ∧ X = 3 ^ k
  · exact h1 f d k₀ hmon hd hbound X hX hpow
  · exact h2 f d k₀ hmon hd hbound X hX hpow

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H1_R2_H1_R1
