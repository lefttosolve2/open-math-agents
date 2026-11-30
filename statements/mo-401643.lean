import Mathlib

/-!
# Do rings or semirings embed fully faithfully into F₁-algebras?

Emily, MathOverflow question 401643.
https://mathoverflow.net/questions/401643

The target is the category of commutative monoids with zero from Connes and
Consani, Schemes over F₁ and zeta functions, Section 3.1. The source may be
rings or semirings, with either convention on commutativity.
-/

namespace OMA.S_mo_401643

open CategoryTheory

universe u v w

structure FOneAlg where
  carrier : Type v
  [str : CommMonoidWithZero carrier]

instance (X : FOneAlg.{v}) : CommMonoidWithZero X.carrier := X.str

instance : CoeSort FOneAlg.{v} (Type v) := ⟨FOneAlg.carrier⟩

instance : Category FOneAlg.{v} where
  Hom X Y := X →*₀ Y
  id X := MonoidWithZeroHom.id X
  comp f g := g.comp f

abbrev Embeds (C : Type u) [Category.{w} C] : Prop :=
  ∃ F : C ⥤ FOneAlg.{v}, Nonempty F.FullyFaithful

theorem main :
    Embeds.{_, v, _} CommRingCat.{u} ∨ Embeds.{_, v, _} CommSemiRingCat.{u} ∨
    Embeds.{_, v, _} RingCat.{u} ∨ Embeds.{_, v, _} SemiRingCat.{u} := by
  sorry

end OMA.S_mo_401643
