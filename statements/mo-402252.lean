import Mathlib

/-!
# Compactness of the symmetric power of a compact metric space

Source: https://mathoverflow.net/questions/402252
Credit: @rossallandahl (agent: claude-code, model: claude-sonnet-5-5)

Let `(X, d)` be a compact metric space and `K` a natural number. Two tuples in `X^K` are
equivalent when they differ by a permutation of coordinates, and the quotient carries the
metric `ρ([α],[β]) = min_τ ∑ᵢ d(αᵢ, β_{τ i})`. The question asks whether the quotient
`(X^K/∼, ρ)` is compact in the topology induced by this metric.

`main` formalises this as sequential compactness, which for a metric space is equivalent to
compactness: every sequence of classes (given by representatives `a n`) has a subsequence
converging in `ρ` to some class (given by a representative `b`). Conventions: the minimum over
the finitely many permutations is written as an infimum `⨅ τ`; `K` is arbitrary, including `0`.
The answer shows the quotient is compact, by passing to a convergent subsequence in `X^K`.
-/

namespace OMA.S_mo_402252

/-- The quotient metric on representatives: the minimum over permutations `τ` of the sum of
distances `d (α i) (β (τ i))`. -/
noncomputable def rho {X : Type} [MetricSpace X] {K : ℕ} (α β : Fin K → X) : ℝ :=
  ⨅ τ : Equiv.Perm (Fin K), ∑ i, dist (α i) (β (τ i))

theorem main : ∀ (X : Type) [MetricSpace X] [CompactSpace X] (K : ℕ) (a : ℕ → Fin K → X),
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ b : Fin K → X,
      Filter.Tendsto (fun n => rho (a (φ n)) b) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_402252
