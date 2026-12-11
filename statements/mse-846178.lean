import Mathlib

/-!
# ker α = ker α² iff ker α ∩ im α = 0

The question: let `V` be a vector space over a field `F` and `α ∈ End(V)`. Show `ker(α) = ker(α²)` iff `ker(α)` and `im(α)` are linearly disjoint (`ker α ∩ im α = {0}`). If `v = α w` is in `ker α`, then `w ∈ ker α² = ker α`, so `v = 0`; conversely, for `v ∈ ker α²`, `α v ∈ ker α ∩ im α = 0`.

Source: https://math.stackexchange.com/questions/846178
-/

namespace OMA.S_mse_846178

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (f : V →ₗ[K] V), LinearMap.ker f = LinearMap.ker (f ∘ₗ f) ↔ LinearMap.ker f ⊓ LinearMap.range f = ⊥ := by
  sorry

end OMA.S_mse_846178
