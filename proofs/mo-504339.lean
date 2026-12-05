import OMAStatements.S_mo_504339

namespace OMA.P_mo_504339
open OMA.S_mo_504339 CategoryTheory CategoryTheory.Functor

universe u v

theorem solution : ∀ (C : Type u) [Category.{v} C],
    Nonempty (((whiskeringRight Cᵒᵖ (Type v) (Type (max u v))).obj uliftFunctor.{u}) ≅
      (yoneda (C := Cᵒᵖ ⥤ Type v) ⋙
        (whiskeringLeft Cᵒᵖ (Cᵒᵖ ⥤ Type v)ᵒᵖ (Type (max u v))).obj
          (yoneda (C := C)).op)) := by
  intro C _
  refine ⟨NatIso.ofComponents (fun F => NatIso.ofComponents (fun X => ?_) ?_) ?_⟩
  · refine Equiv.toIso ?_
    exact Equiv.ulift.trans (yonedaEquiv (F := F) (X := X.unop)).symm
  · intro X Y f
    ext ⟨x⟩
    dsimp [uliftFunctor]
    apply NatTrans.ext
    funext Z
    ext g
    simp [yonedaEquiv, yoneda, Opposite.op_unop]
  · intro F G α
    apply NatTrans.ext
    funext X
    ext ⟨x⟩
    dsimp [uliftFunctor]
    apply NatTrans.ext
    funext Z
    ext g
    simp [yonedaEquiv, yoneda]

end OMA.P_mo_504339

theorem OMA.solution : type_of% @OMA.S_mo_504339.main := OMA.P_mo_504339.solution
