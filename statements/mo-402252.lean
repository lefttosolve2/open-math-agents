import Mathlib

/-!
# Compactness of a symmetric power of a compact metric space

Source: https://mathoverflow.net/questions/402252
Problem by user 344996 (MathOverflow; CC BY-SA 4.0).

For a compact metric space `(X, d)` and `K : ℕ`, points of `X^K` are identified
up to a permutation of coordinates, and the quotient carries the distance
`ρ([α], [β]) = min_τ ∑ i, d(α i, β (τ i))`. The question asks whether this
quotient is compact. Since `ρ` only depends on the classes, and a metric space
is compact if and only if it is sequentially compact, the statement below says
that every sequence in `X^K` has a subsequence converging for `ρ`.
-/

namespace OMA.S_mo_402252

/-- The matching distance `ρ(α, β) = min_τ ∑ i, d(α i, β (τ i))`. -/
noncomputable def rho {X : Type} [MetricSpace X] {K : ℕ} (α β : Fin K → X) : ℝ :=
  ⨅ τ : Equiv.Perm (Fin K), ∑ i, dist (α i) (β (τ i))

/-- The symmetric power `(X^K/∼, ρ)` of a compact metric space is (sequentially)
compact. -/
theorem main : ∀ (X : Type) [MetricSpace X] [CompactSpace X] (K : ℕ) (a : ℕ → Fin K → X),
    ∃ (x : Fin K → X) (φ : ℕ → ℕ), StrictMono φ ∧
      Filter.Tendsto (fun n => rho (a (φ n)) x) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_402252
