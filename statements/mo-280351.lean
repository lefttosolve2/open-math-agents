import Mathlib

/-!
# Special modules over symmetric algebras

Source: https://mathoverflow.net/questions/280351
Credit: @SirMacke

Let `A` be a symmetric connected finite dimensional algebra over a field `k`. A pair of modules
`(X, M)`, neither having a nonzero projective direct summand, is *cute* if `Ext^l(X, M) ≠ 0` for
some `l ≥ 1` but `Ext^(l+i)(X, M) = 0` for all `i ≥ 1`.

Stated here: the second question, "Are there cute tuples when the field is finite?", read as:
there is a finite field `k`, a symmetric connected finite dimensional `k`-algebra `A` and a cute
pair of finitely generated (equivalently finite dimensional) `A`-modules.
Not stated: the first question ("is there an easy construction of cute tuples?"), which is not a
precise proposition, and the parenthetical variant for other fields consisting of roots of unity.

Conventions:
* modules are left modules, finitely generated (the usual module category of a finite
  dimensional algebra); `Ext` is Mathlib's `Abelian.Ext` in `ModuleCat A`.
* symmetric: there is a `k`-linear form `t : A → k` with `t (a * b) = t (b * a)` such that the
  bilinear form `(a, b) ↦ t (a * b)` is nondegenerate.
* connected: `A` is nonzero and `0`, `1` are its only central idempotents (`A` is indecomposable
  as an algebra).
* "having no projective direct summands": every direct summand of the module that is projective
  is zero.
The source adds "we can assume that `M` is indecomposable always"; this is not imposed here. It
does not change the answer: `Ext` commutes with finite direct sums in the second variable, so a
cute pair gives a cute pair with `M` indecomposable.
-/

namespace OMA.S_mo_280351

open CategoryTheory

/-- `A` is a symmetric `k`-algebra: it carries a symmetric associative nondegenerate
bilinear form, given by a trace-like linear form `t`. -/
def IsSymmetricAlgebra (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ t : A →ₗ[k] k, (∀ a b : A, t (a * b) = t (b * a)) ∧
    ∀ a : A, (∀ b : A, t (a * b) = 0) → a = 0

/-- `A` is connected: nonzero, and its only central idempotents are `0` and `1`. -/
def IsConnectedAlgebra (A : Type) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ e : A, e ∈ Subring.center A → IsIdempotentElem e → e = 0 ∨ e = 1

/-- The module `X` has no nonzero projective direct summand. -/
def NoProjectiveSummand {A : Type} [Ring A] (X : ModuleCat.{0} A) : Prop :=
  ∀ P Q : Submodule A X, IsCompl P Q → Module.Projective A P → P = ⊥

/-- `(X, M)` is a cute tuple. -/
def IsCute {A : Type} [Ring A] (X M : ModuleCat.{0} A) : Prop :=
  NoProjectiveSummand X ∧ NoProjectiveSummand M ∧
    ∃ l : ℕ, 1 ≤ l ∧ Nontrivial (Abelian.Ext.{0} X M l) ∧
      ∀ i : ℕ, 1 ≤ i → Subsingleton (Abelian.Ext.{0} X M (l + i))

theorem main :
    ∃ (k : Type) (_ : Field k) (_ : Finite k) (A : Type) (_ : Ring A) (_ : Algebra k A),
      FiniteDimensional k A ∧ IsSymmetricAlgebra k A ∧ IsConnectedAlgebra A ∧
      ∃ X M : ModuleCat.{0} A, Module.Finite A X ∧ Module.Finite A M ∧ IsCute X M := by
  sorry

end OMA.S_mo_280351
