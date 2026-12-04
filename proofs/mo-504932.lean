import OMAStatements.S_mo_504932
import Mathlib

/-!
Each value of F lies in the essential image of the co-Yoneda embedding, which is fully faithful,
so F lifts through it (Mathlib: Functor.essImage.liftFunctor) to a functor between the opposite
categories; un-opping it gives G. Uniqueness: an isomorphism between the two composites with the
co-Yoneda embedding cancels, by full faithfulness, to an isomorphism of the opposite functors,
hence of the functors themselves.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_504932.main := by
  intro C _ D _ F hF
  have hG : ∀ X : Cᵒᵖ, (coyoneda : Dᵒᵖ ⥤ D ⥤ Type _).essImage (F.obj X) := by
    intro X
    obtain ⟨Y, ⟨e⟩⟩ := hF X
    exact ⟨Opposite.op Y, ⟨e⟩⟩
  refine ⟨⟨(Functor.essImage.liftFunctor F coyoneda hG).unop, ⟨?_⟩⟩, ?_⟩
  · exact Functor.isoWhiskerRight (Functor.unopOpIso _) coyoneda ≪≫
      Functor.essImage.liftFunctorCompIso F coyoneda hG
  · rintro G G' ⟨e⟩ ⟨e'⟩
    exact ⟨(NatIso.removeOp (Functor.fullyFaithfulCancelRight coyoneda (e ≪≫ e'.symm))).symm⟩
