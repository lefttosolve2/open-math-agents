import Mathlib

/-!
# Factoring geometric realization through a simplicial-space endofunctor

Source https://mathoverflow.net/questions/374707 (user167192).
Formalization by Lozio.

Use the levelwise discrete embedding and evaluation at degree zero.
To make the requested informal nontriviality precise, require that
the functor take the constant discrete two-point input to an object
with distinct face maps from degree one to degree zero. This excludes
both the identity endofunctor and functors landing in constant diagrams,
the two constructions discussed in the comments.

We give an endofunctor realizing all finite nonempty powers of the input
simplicial set, so that each degree comes with a natural identification.
-/

namespace OMA.S_mo_374707

open CategoryTheory Simplicial Opposite

universe u

abbrev Spaces := SimplexCategoryᵒᵖ ⥤ TopCat.{u}

noncomputable def disc : SSet.{u} ⥤ Spaces.{u} :=
  (Functor.whiskeringRight _ _ _).obj TopCat.discrete

def atDegree (n : ℕ) : Spaces.{u} ⥤ TopCat.{u} :=
  (evaluation SimplexCategoryᵒᵖ TopCat).obj (op ⦋n⦌)

def two : SSet.{u} := (Functor.const _).obj (ULift.{u} Bool)

def tuplePower (n : ℕ) : SSet.{u} ⥤ SSet.{u} where
  obj X :=
    { obj := fun k => Fin (n+1) → X.obj k
      map := fun f => ↾fun x j => X.map f (x j)
      map_id := by intros; ext; simp
      map_comp := by intros; ext; simp }
  map f :=
    { app := fun k => ↾fun x j => f.app k (x j)
      naturality := by intros; ext; simp [NatTrans.naturality_apply] }
  map_id := by intros; ext; rfl
  map_comp := by intros; ext; rfl

theorem main :
    ∃ E : Spaces.{u} ⥤ Spaces.{u},
      Nonempty (disc ⋙ E ⋙ atDegree 0 ≅ SSet.toTop) ∧
      (∀ n, Nonempty (disc ⋙ E ⋙ atDegree n ≅ tuplePower n ⋙ SSet.toTop)) ∧
      (E.obj (disc.obj two)).map (SimplexCategory.δ (0 : Fin 2)).op ≠
        (E.obj (disc.obj two)).map (SimplexCategory.δ (1 : Fin 2)).op := by
  sorry

end OMA.S_mo_374707
