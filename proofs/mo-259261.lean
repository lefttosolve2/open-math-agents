import OMAStatements.S_mo_259261
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_259261.main := by
  intro C _ T
  have e : T.free ⋙ T.forget ≅ (T : C ⥤ C) := NatIso.ofComponents (fun X => Iso.refl _) (by
    intro X Y f; simp [Monad.free, Monad.forget])
  refine ⟨fun h => ?_, fun hc h => ?_⟩
  · exact Functor.isRightAdjoint_of_iso e
  · haveI : (T.free ⋙ T.forget).IsRightAdjoint := Functor.isRightAdjoint_of_iso e.symm
    exact isRightAdjoint_triangle_lift_monadic T.forget
