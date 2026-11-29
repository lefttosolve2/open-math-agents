import Mathlib

/-!
# The canonical map from a tensor product of duals to the dual of the tensor product is injective when the source is torsion-free

Source: https://mathoverflow.net/questions/321868

For modules `M`, `N` over a commutative ring `k`, the question considers the canonical map
`Φ : M* ⊗ N* → (M ⊗ N)*` with `Φ (φ₁ ⊗ φ₂) (u ⊗ v) = φ₁ u * φ₂ v`, states the proposition that
over an integral domain `k` the map `Φ` is injective as soon as `M* ⊗ N*` is torsion-free, and
asks (Question 1) whether this proposition is known. We state that proposition for arbitrary
`k`-modules `M` and `N`; the map `Φ` is Mathlib's `TensorProduct.dualDistrib k M N`.
-/

namespace OMA.S_mo_321868

open scoped TensorProduct

theorem main : ∀ (k : Type) [CommRing k] [IsDomain k] (M N : Type) [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N]
    [Module.IsTorsionFree k (Module.Dual k M ⊗[k] Module.Dual k N)],
    Function.Injective (TensorProduct.dualDistrib k M N) := by
  sorry

end OMA.S_mo_321868
