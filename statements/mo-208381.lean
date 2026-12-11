import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Category.Profinite.Basic
import Mathlib.CategoryTheory.Limits.Filtered

open CategoryTheory CategoryTheory.Limits

universe u

namespace OMA.S_mo_208381

/-- A profinite algebra is a cofiltered limit of algebras with finite underlying Stone spaces. -/
def IsProfinite (T : Monad Profinite.{u}) : ObjectProperty T.Algebra := fun A =>
  ∃ (J : Type u) (cat : SmallCategory J),
    ∃ (_ : @IsCofiltered J cat), ∃ (D : J ⥤ T.Algebra) (π : (Functor.const J).obj A ⟶ D),
      (∀ j, Finite (D.obj j).A) ∧ Nonempty (IsLimit (⟨A, π⟩ : Cone D))

/-- The restriction of the Eilenberg–Moore forgetful functor to profinite algebras. -/
def forgetProfinite (T : Monad Profinite.{u}) :
    (IsProfinite T).FullSubcategory ⥤ Profinite.{u} :=
  (IsProfinite T).ι ⋙ T.forget

/-- [MathOverflow 208381](https://mathoverflow.net/questions/208381/monadicity-of-profinite-algebras)

Is the category of profinite $T$-algebra for a monad $T$ on $\mathbf{Stone}$ monadic over $\mathbf{Stone}$?
Or, is there any other similar example?
-/
theorem main : ∀ T : Monad Profinite.{u}, Nonempty (MonadicRightAdjoint (forgetProfinite T)) := by
  sorry

end OMA.S_mo_208381
