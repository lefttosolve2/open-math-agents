import Mathlib.AlgebraicTopology.ModelCategory.Basic
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.FiberedCategory.Fibered

/-!
# Are fibered categories fibrant objects in some model structure on Cat/C?

Source: https://mathoverflow.net/questions/376110

Given a small category `C`, consider the slice category `Over (Cat.of C)` of small categories
equipped with a functor to `C`. This asks whether for every small category `C` there exists a
model structure on `Over (Cat.of C)` in which the fibrant objects are precisely the fibered
categories over `C` (objects `X` whose projection functor `X.hom.toFunctor` is fibered in the
sense of Grothendieck / Vistoli Definition 3.5).
-/

namespace OMA.S_mo_376110

open CategoryTheory HomotopicalAlgebra

theorem main :
    ∀ (C : Type) [SmallCategory C],
      ∃ inst : ModelCategory (Over (Cat.of C)),
        letI := inst
        ∀ X : Over (Cat.of C), IsFibrant X ↔ X.hom.toFunctor.IsFibered := by
  sorry

end OMA.S_mo_376110
