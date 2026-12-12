import Mathlib

/-!
# An abelian transitive permutation group acts without fixed points

The question: assume `G` is an abelian transitive subgroup of `S_A`; show that `σ(a) ≠ a` for all `σ ∈ G` other than `1` and all `a ∈ A`. If `σ(a) = a`, then every `b ∈ A` is `τ(a)` for some `τ ∈ G`, and `σ(b) = στ(a) = τσ(a) = τ(a) = b`, so `σ = 1`.

Source: https://math.stackexchange.com/questions/2893306
-/

namespace OMA.S_mse_2893306

theorem main : ∀ (A : Type) (G : Subgroup (Equiv.Perm A)), (∀ σ ∈ G, ∀ τ ∈ G, σ * τ = τ * σ) → (∀ a b : A, ∃ σ ∈ G, σ a = b) → ∀ σ ∈ G, σ ≠ 1 → ∀ a, σ a ≠ a := by
  sorry

end OMA.S_mse_2893306
