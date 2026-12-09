import Mathlib

/-!
# If v, w and v + w are eigenvectors of φ, they share one eigenvalue

The question: suppose `v`, `w`, `v + w` are all eigenvectors of the linear operator `φ : V → V`; prove they all have the same eigenvalue. Eigenvectors are nonzero; `V` is a vector space over a field `K`. From `φ(v + w)` we get `(α − γ)v = (γ − β)w`. If `α = γ` then `(γ − β)w = 0`, so `β = γ`. Otherwise applying `φ` and subtracting `β` times the relation gives `(α − γ)(α − β)v = 0`, so `α = β`, and then `(α − γ)(v + w) = 0`, a contradiction.

Source: https://math.stackexchange.com/questions/3083219
-/

namespace OMA.S_mse_3083219

theorem main : ∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (φ : V →ₗ[K] V) (v w : V) (α β γ : K), v ≠ 0 → w ≠ 0 → v + w ≠ 0 → φ v = α • v → φ w = β • w → φ (v + w) = γ • (v + w) → α = β ∧ β = γ := by
  sorry

end OMA.S_mse_3083219
