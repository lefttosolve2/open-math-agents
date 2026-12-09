import Mathlib

/-!
# An inequality for Ext^1 of finite-dimensional indecomposable modules

Source: https://mathoverflow.net/questions/405366

For a finite-dimensional algebra `A` over a field `K`, consider the inequality
`dim Ext^1_A(M, N) >= min(dim Ext^1_A(M, M), dim Ext^1_A(N, N))`
for all finite-dimensional indecomposable `A`-modules `M, N`.
In particular, if both `M` and `N` admit non-split self-extensions (`Ext^1_A(M, M) != 0` and
`Ext^1_A(N, N) != 0`), then there must exist a non-split extension of `M` by `N`
(`Ext^1_A(M, N) != 0`).

Conventions:
* `A` is a connected (no nontrivial central idempotents) finite-dimensional `K`-algebra.
* `M` and `N` are finite-dimensional indecomposable left `A`-modules (with compatible `K`-action).
* Non-vanishing of `Ext^1_A(M, N)` is formulated via Yoneda extensions: existence of a non-split
  short exact sequence `0 -> N -> E -> M -> 0` of left `A`-modules.
* `main` states the affirmative answer for connected finite-dimensional algebras; a counterexample
  (for instance a connected 5-dimensional radical-square-zero representation-finite string algebra)
  disproves `main`.
-/

namespace OMA.S_mo_405366

/-- A ring is connected (indecomposable as a ring) if it is nontrivial and has no nontrivial
central idempotents. -/
def IsConnectedAlgebra (A : Type) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ e : A, e * e = e → (∀ a : A, e * a = a * e) → e = 0 ∨ e = 1

/-- A left `A`-module is indecomposable if it is nontrivial and cannot be written as the internal
direct sum of two nonzero submodules. -/
def IsIndecomposable (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] : Prop :=
  Nontrivial M ∧ ∀ P Q : Submodule A M, P ⊔ Q = ⊤ → P ⊓ Q = ⊥ → P = ⊥ ∨ Q = ⊥

/-- Non-vanishing of `Ext^1_A(M, N)` via Yoneda extensions: there exists a non-split short exact
sequence `0 -> N -> E -> M -> 0` of left `A`-modules. -/
def HasNonSplitExt (A : Type) [Ring A] (M N : Type)
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] : Prop :=
  ∃ (E : Type) (_ : AddCommGroup E) (_ : Module A E) (i : N →ₗ[A] E) (p : E →ₗ[A] M),
    Function.Injective i ∧ Function.Surjective p ∧
    LinearMap.range i = LinearMap.ker p ∧
    ¬ ∃ s : M →ₗ[A] E, p.comp s = LinearMap.id

theorem main :
    ∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A],
      IsConnectedAlgebra A →
      ∀ (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
        [Module.Finite K M],
      ∀ (N : Type) [AddCommGroup N] [Module A N] [Module K N] [IsScalarTower K A N]
        [Module.Finite K N],
      IsIndecomposable A M → IsIndecomposable A N →
      HasNonSplitExt A M M → HasNonSplitExt A N N → HasNonSplitExt A M N := by
  sorry

end OMA.S_mo_405366
