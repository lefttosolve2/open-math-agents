import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Order.Atoms

/-!
# Hom-order preservation on maximal submodules of finite-dimensional modules

Source: https://mathoverflow.net/questions/95972
Credit: @gawydion

For finite-dimensional modules `M` and `N` of the same `k`-dimension over a `k`-algebra `R`,
the hom-order `M ≤_hom N` means `dim_k Hom_R(X, M) ≤ dim_k Hom_R(X, N)` for every
finite-dimensional `R`-module `X`. The question asks whether, given `M ≤_hom N` and a maximal
submodule `M₁` of `M`, there always exists a maximal submodule `N₁` of `N` such that
`M₁ ≤_hom N₁`.
-/

namespace OMA.S_mo_95972

/-- The hom-order `M ≤_hom N` between `k`-linear `R`-modules of equal `k`-dimension. -/
def HomLe (k R : Type) [Field k] [Ring R] [Algebra k R]
    (M N : Type) [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] [SMulCommClass k R M]
    [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N] [SMulCommClass k R N] : Prop :=
  Module.finrank k M = Module.finrank k N ∧
  ∀ (X : Type) [AddCommGroup X] [Module k X] [Module R X] [IsScalarTower k R X]
    [SMulCommClass k R X] [Module.Finite k X],
    Module.finrank k (X →ₗ[R] M) ≤ Module.finrank k (X →ₗ[R] N)

theorem main :
    ∀ (k R : Type) [Field k] [Ring R] [Algebra k R]
      (M N : Type) [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] [SMulCommClass k R M]
      [Module.Finite k M]
      [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N] [SMulCommClass k R N]
      [Module.Finite k N],
      HomLe k R M N →
      ∀ M₁ : Submodule R M, IsCoatom M₁ →
        ∃ N₁ : Submodule R N, IsCoatom N₁ ∧ HomLe k R M₁ N₁ := by
  sorry

end OMA.S_mo_95972
