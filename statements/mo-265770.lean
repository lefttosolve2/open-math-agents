import Mathlib

/-!
# The subtlety with (an algebraic phrasing of) the Whitehead conjecture?

Source: https://mathoverflow.net/questions/265770
Credit: @King-ty

For a set `r` of relators in a free group, the relation module is the
abelianization of their normal closure.  The presented group acts by
conjugation, and the relators supply a distinguished family in this module.
The algebraic Whitehead conjecture says that if this family is a basis, then
so is the family determined by any subset of the relators.
-/

namespace OMA.S_mo_265770

open scoped MonoidAlgebra

universe u

/-- The kernel of the canonical map from a free group to a presented group. -/
abbrev RelationSubgroup {X : Type u} (r : Set (FreeGroup X)) : Subgroup (FreeGroup X) :=
  Subgroup.normalClosure r

/-- The relation module before installing its group-ring scalar action. -/
abbrev RelationAddModule {X : Type u} (r : Set (FreeGroup X)) : Type u :=
  Additive (Abelianization (RelationSubgroup r))

/-- Conjugation by an element of a normal subgroup acts trivially on its
abelianization. -/
def abelianization_conj {X : Type u} {r : Set (FreeGroup X)}
    (n : RelationSubgroup r) :
    Abelianization.map (MulAut.conj n).toMonoidHom =
      MonoidHom.id (Abelianization (RelationSubgroup r)) := by
  apply Abelianization.hom_ext
  ext x
  simp [mul_comm, mul_left_comm, mul_assoc]

/-- The conjugation representation of the free group on the relation module. -/
def freeConjugationRepresentation {X : Type u} (r : Set (FreeGroup X)) :
    FreeGroup X →* Module.End ℤ (RelationAddModule r) where
  toFun g :=
    (MonoidHom.toAdditive
      (Abelianization.map (MulAut.conjNormal g).toMonoidHom)).toIntLinearMap
  map_one' := by
    ext x
    change Abelianization.map (MulAut.conjNormal (1 : FreeGroup X)).toMonoidHom
      (Additive.toMul x) = Additive.toMul x
    rw [map_one]
    change Abelianization.map (MonoidHom.id (RelationSubgroup r))
      (Additive.toMul x) = Additive.toMul x
    rw [Abelianization.map_id]
    rfl
  map_mul' g h := by
    ext x
    change Abelianization.map (MulAut.conjNormal (g * h)).toMonoidHom (Additive.toMul x) =
      Abelianization.map (MulAut.conjNormal g).toMonoidHom
        (Abelianization.map (MulAut.conjNormal h).toMonoidHom (Additive.toMul x))
    rw [map_mul, Abelianization.map_map_apply]
    rfl

/-- The representation of the presented group on its relation module.
The lift is well-defined because inner automorphisms become trivial after
abelianization. -/
def conjugationRepresentation {X : Type u} (r : Set (FreeGroup X)) :
    Representation ℤ (PresentedGroup r) (RelationAddModule r) :=
  QuotientGroup.lift (RelationSubgroup r) (freeConjugationRepresentation r) (by
    intro n hn
    let n' : RelationSubgroup r := ⟨n, hn⟩
    have heq :
        Abelianization.map (MulAut.conjNormal n).toMonoidHom =
          MonoidHom.id (Abelianization (RelationSubgroup r)) := by
      change Abelianization.map (MulAut.conjNormal (n' : FreeGroup X)).toMonoidHom = _
      rw [MulAut.conjNormal_val]
      exact abelianization_conj n'
    ext x
    change Abelianization.map (MulAut.conjNormal n).toMonoidHom x = x
    rw [heq]
    rfl)

/-- The relation module as a module over the integral group ring. -/
abbrev RelationModule {X : Type u} (r : Set (FreeGroup X)) : Type u :=
  (conjugationRepresentation r).asModule

/-- The image in the relation module of a distinguished relator. -/
def relatorImage {X : Type u} (r : Set (FreeGroup X)) (x : r) : RelationModule r :=
  Additive.ofMul (Abelianization.of
    (⟨x.1, Subgroup.subset_normalClosure x.2⟩ : RelationSubgroup r))

/-- The distinguished relator images freely generate the relation module. -/
def FreeRelationModule {X : Type u} (r : Set (FreeGroup X)) : Prop :=
  ∃ b : Module.Basis r (MonoidAlgebra ℤ (PresentedGroup r)) (RelationModule r),
    ∀ x, b x = relatorImage r x

/-- The algebraic formulation of the Whitehead conjecture in the source. -/
theorem main : ∀ {X : Type u} (r : Set (FreeGroup X)),
    FreeRelationModule r → ∀ r' : Set (FreeGroup X), r' ⊆ r → FreeRelationModule r' := by
  sorry

end OMA.S_mo_265770
