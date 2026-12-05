import Mathlib

/-! # When are diagrams of cofibrations projectively cofibrant?
https://mathoverflow.net/questions/70612

A sufficient shape criterion: in a well-founded poset, suppose every nonminimal
vertex has a greatest strict predecessor. Branching above a vertex is unrestricted.
The lifting conclusion is the LLP from the initial diagram, with its unique
upper horizontal map suppressed. No properness or presentability is needed.
-/
namespace OMA.S_mo_70612
open CategoryTheory HomotopicalAlgebra
universe w v u

def Parent {P : Type w} [PartialOrder P] (a b : P) : Prop :=
  a < b ∧ ∀ c, c < b → c ≤ a

theorem main : ∀ (P : Type w) [PartialOrder P], WellFounded ((· < ·) : P → P → Prop) →
    (∀ b : P, (∃ a, a < b) → ∃ a, Parent a b) →
    ∀ (M : Type u) [Category.{v} M] [ModelCategory M] (F : P ⥤ M),
    (∀ a, IsCofibrant (F.obj a)) → (∀ {a b : P} (f : a ⟶ b), Cofibration (F.map f)) →
    ∀ (X Y : P ⥤ M) (p : X ⟶ Y), (∀ a, Fibration (p.app a)) →
    (∀ a, WeakEquivalence (p.app a)) → ∀ t : F ⟶ Y, ∃ l : F ⟶ X, l ≫ p = t := by sorry
end OMA.S_mo_70612
