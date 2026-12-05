import Mathlib

/-!
# Length of exceptional sequences

Source: MathOverflow question 342461, https://mathoverflow.net/questions/342461

Let `A` be a finite dimensional algebra over a field `k`. A module `M` is called exceptional in
case `End_A(M) = k` and `Ext_A^i(M, M) = 0` for `i > 0`. A pair `(M, N)` is called exceptional in
case `M` and `N` are exceptional and `Ext_A^l(N, M) = 0` for all `l ≥ 0`, and a sequence
`(M_1, …, M_t)` is exceptional when its pairs are exceptional. The question asks:

Is it true that the length of an exceptional sequence is at most `n`, where `n` is the number of
simple modules of the algebra (at least when the algebra has finite global dimension or is
representation-finite)?

`main` states the positive answer for all finite dimensional algebras; a disproof is an algebra
with an exceptional sequence longer than its number of simple modules.

Formalization.
* Modules are finitely generated left `A`-modules in `ModuleCat A`, and `Ext` is
  `CategoryTheory.Abelian.Ext` in this abelian category; vanishing means `Subsingleton`, and
  `Ext^0` is `Hom`.
* `End_A(M) = k` means `M ≠ 0` and every `A`-linear endomorphism of `M` is multiplication by a
  scalar of `k`.
* The post literally imposes the pair condition only on consecutive terms `(M_i, M_{i+1})`. With
  that reading the question is trivial: for `A = k × k` with simples `S₁, S₂`, the sequence
  `S₁, S₂, S₁, S₂, …` is arbitrarily long. As in the cited hereditary literature, the condition
  is imposed on all pairs `(M_i, M_j)` with `i < j`: `Ext^l(M_j, M_i) = 0` for all `l ≥ 0`.
* `HasNSimples A n` says that `A` has exactly `n` simple modules up to isomorphism.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_342461

open CategoryTheory

def HasNSimples (A : Type) [Ring A] (n : ℕ) : Prop :=
  ∃ S : Fin n → ModuleCat.{0} A, (∀ i, IsSimpleModule A (S i)) ∧
    (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
      ∀ X : ModuleCat.{0} A, IsSimpleModule A X → ∃ i, Nonempty (X ≅ S i)

def IsExceptional (K A : Type) [Field K] [Ring A] [Algebra K A] (M : ModuleCat.{0} A) :
    Prop :=
  Module.Finite A M ∧ Nontrivial M ∧
    (∀ f : M →ₗ[A] M, ∃ c : K, ∀ x : M, f x = algebraMap K A c • x) ∧
      ∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext.{0} M M i)

def IsExceptionalSequence (K A : Type) [Field K] [Ring A] [Algebra K A] {t : ℕ}
    (M : Fin t → ModuleCat.{0} A) : Prop :=
  (∀ i, IsExceptional K A (M i)) ∧
    ∀ i j : Fin t, i < j → ∀ l : ℕ, Subsingleton (Abelian.Ext.{0} (M j) (M i) l)

theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A], FiniteDimensional K A →
      ∀ n : ℕ, HasNSimples A n → ∀ (t : ℕ) (M : Fin t → ModuleCat.{0} A),
        IsExceptionalSequence K A M → t ≤ n := by
  sorry

end OMA.S_mo_342461
