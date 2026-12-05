import OMAStatements.S_mo_504339
import Mathlib

open CategoryTheory CategoryTheory.Functor

theorem OMA.solution : type_of% @OMA.S_mo_504339.main := by
  intro C _
  refine ⟨(NatIso.ofComponents (fun P => yonedaOpCompYonedaObj P) ?_).symm⟩
  intro P Q α
  ext X g
  apply ULift.ext
  dsimp [yonedaOpCompYonedaObj, largeCurriedYonedaLemma, yonedaEquiv]
  rfl
