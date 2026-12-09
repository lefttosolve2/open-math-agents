import Mathlib

/-!
# Permutations of Hopf algebras

Source: https://mathoverflow.net/questions/277013
Credit: @SirMacke

The source: let `A` be a connected finite dimensional Hopf algebra. It is selfinjective, so there is
a permutation `π` (the Nakayama permutation) with `soc(P_i) = top(P_{π(i)})` for the indecomposable
projective `A`-modules `P_i`. "Can any permutation appear as such a permutation associated to a Hopf
algebra?"

Reading of the source (stated here as the yes/no question it asks):
* "connected" is taken in the sense of the representation theory of finite dimensional algebras
  used in the question: `A` is indecomposable as an algebra, i.e. its only central idempotents are
  `0` and `1` (equivalently, its Gabriel quiver is connected).
* No base field is fixed in the source, so the field is existentially quantified.
* The simple modules `S i` (the tops `top(P_i)`) are indexed by `Fin n`, one for each isomorphism
  class; `P i` is an indecomposable projective module mapping onto `S i` (its projective cover),
  and the Nakayama permutation `σ` is given by `soc(P i) ≅ S (σ i)`. As the labelling of the simple
  modules is arbitrary, a permutation "appears" when it is the Nakayama permutation for some labelling,
  i.e. up to conjugation, which is how the source's question must be read.
* `n ≥ 1` since every Hopf algebra has at least one simple module (the trivial one).

`main` asserts that the answer is yes: every permutation of every finite nonempty set appears.
-/

namespace OMA.S_mo_277013

open CategoryTheory

/-- The socle of a module: the sum of all of its simple submodules. -/
def socle (A M : Type*) [Ring A] [AddCommGroup M] [Module A M] : Submodule A M :=
  sSup {N : Submodule A M | IsSimpleModule A N}

/-- An algebra is connected (indecomposable as an algebra) when its only central idempotents are
`0` and `1`. -/
def IsConnectedAlgebra (A : Type*) [Ring A] : Prop :=
  ∀ e : A, IsIdempotentElem e → e ∈ Subring.center A → e = 0 ∨ e = 1

/-- `σ` is the Nakayama permutation of `A` for a labelling `S : Fin n → ModuleCat A` of its simple
modules (one per isomorphism class), with indecomposable projective covers `P i` of `S i`:
`soc (P i) ≅ top (P (σ i)) = S (σ i)`. -/
def IsNakayamaPermutation (A : Type) [Ring A] (n : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (S : Fin n → ModuleCat.{0} A) (P : Fin n → ModuleCat.{0} A),
    (∀ i, IsSimpleModule A (S i)) ∧
    (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
    (∀ M : ModuleCat.{0} A, IsSimpleModule A M → ∃ i, Nonempty (M ≅ S i)) ∧
    (∀ i, Projective (P i)) ∧
    (∀ i, Indecomposable (P i)) ∧
    (∀ i, ∃ f : P i ⟶ S i, Function.Surjective f.hom) ∧
    (∀ i, Nonempty (socle A (P i) ≃ₗ[A] S (σ i)))

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ σ : Equiv.Perm (Fin n),
      ∃ (k : Type) (_ : Field k) (A : Type) (_ : Ring A) (_ : HopfAlgebra k A),
        FiniteDimensional k A ∧ IsConnectedAlgebra A ∧ IsNakayamaPermutation A n σ := by
  sorry

end OMA.S_mo_277013
