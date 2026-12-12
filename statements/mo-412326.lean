import Mathlib

/-!
# A bounded quiver-and-relations test for distributive indecomposables
Source: https://mathoverflow.net/questions/412326 (Mare)
Credit: @asternberg

Use the opposite algebra R to write right modules on the left.
The test below uses only two vectors and three linear combinations
of paths. For a split bound quiver over an algebraically closed field
check indecomposables through dimension 1 + ∑ᵢ dim eᵢAeᵢ.
Distributivity bounds each vertex dimension by its corner dimension.
The no-gaps theorem of Bongartz makes this finite cutoff exact.
-/
namespace OMA.S_mo_412326
theorem main :
    (∀ (R M : Type) [Ring R] [AddCommGroup M] [Module R M],
      (∀ U V W : Submodule R M, U ⊓ (V ⊔ W) = U ⊓ V ⊔ U ⊓ W) ↔
        ∀ x y : M, ∃ a b c : R, a • (x+y) = b • x ∧ (1-a) • (x+y) = c • y) ∧
    ∀ (D : ℕ) (occurs good : ℕ → Prop),
      (∀ i j, 0 < i → i ≤ j → occurs j → occurs i) →
      (∀ i, occurs i → good i → i ≤ D) →
      ((∀ i, occurs i → good i) ↔ ∀ i ≤ D+1, occurs i → good i) := by
  sorry
end OMA.S_mo_412326
