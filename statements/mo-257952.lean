import Mathlib

/-!
# Representation-finitness and Ext^1

Source: https://mathoverflow.net/questions/257952
Credit: @SirMacke

Question (MathOverflow 257952), quoted from the post:
"Given a non-local selfinjective connected quiver algebra A with indecomposable module M with
`Ext^1(M,M) ≠ 0`. Can `B = End_A(A ⊕ M)` be representation-finite? The answer is no in case `A`
is additionally symmetric."

Formalization notes:
* A (connected) quiver algebra is `KQ/I` with `Q` a finite connected quiver and `I` an admissible
  ideal, over a field `K`. By Gabriel's theorem these are, up to isomorphism, exactly the
  finite-dimensional `K`-algebras that are connected (no central idempotents other than `0`, `1`)
  and split basic (every simple module is one-dimensional over `K`, i.e. `A / rad A ≅ K^n`).
  This is `IsConnectedQuiverAlgebra`.
* Non-local is `¬ IsLocalRing A` (Mathlib's notion of local ring, valid for noncommutative rings).
* Selfinjective: the regular module `A` is injective (`Module.Injective A A`); for
  finite-dimensional algebras left and right selfinjectivity agree.
* Modules are finitely generated (equivalently finite-dimensional) left modules; `M` is
  indecomposable: nonzero and with no decomposition into two nonzero complementary submodules.
* `Ext^1(M,M) ≠ 0` uses Mathlib's `Ext` in `ModuleCat A`.
* `B = End_A(A ⊕ M)` is `Module.End A (A × M)`. Representation-finite means finitely many
  isomorphism classes of finitely generated indecomposable `B`-modules (`RepresentationFinite`).
  Left or right modules give the same notion (by `K`-duality for finite-dimensional algebras).
* `main` states the negative answer (as in the symmetric case): such a `B` is never
  representation-finite. A disproof of `main` gives an example where it is.
-/

namespace OMA.S_mo_257952

/-- `M` is an indecomposable `R`-module: nonzero, and not the direct sum of two nonzero
submodules. -/
def Indecomposable (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ∀ S T : Submodule R M, IsCompl S T → S = ⊥ ∨ T = ⊥

/-- `B` is representation-finite: there are only finitely many isomorphism classes of finitely
generated indecomposable `B`-modules. -/
def RepresentationFinite (B : Type) [Ring B] : Prop :=
  ∃ (n : ℕ) (X : Fin n → ModuleCat.{0} B), ∀ N : ModuleCat.{0} B,
    Module.Finite B N → Indecomposable B N → ∃ i, Nonempty (N ≃ₗ[B] X i)

/-- `A` is (isomorphic to) a quiver algebra `KQ/I` with `Q` finite and connected and `I`
admissible: finite-dimensional, connected and split basic. -/
def IsConnectedQuiverAlgebra (K A : Type) [Field K] [Ring A] [Algebra K A] : Prop :=
  FiniteDimensional K A ∧ Nontrivial A ∧
    (∀ e : A, IsIdempotentElem e → (∀ x : A, x * e = e * x) → e = 0 ∨ e = 1) ∧
    ∀ (S : Type) [AddCommGroup S] [Module A S] [Module K S] [IsScalarTower K A S],
      IsSimpleModule A S → Module.finrank K S = 1

theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A],
      IsConnectedQuiverAlgebra K A → ¬ IsLocalRing A → Module.Injective A A →
      ∀ (M : Type) [AddCommGroup M] [Module A M],
        Module.Finite A M → Indecomposable A M →
        Nontrivial (CategoryTheory.Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A M) 1) →
        ¬ RepresentationFinite (Module.End A (A × M)) := by
  sorry

end OMA.S_mo_257952
