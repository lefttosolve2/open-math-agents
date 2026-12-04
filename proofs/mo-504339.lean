import OMAStatements.S_mo_504339

open CategoryTheory CategoryTheory.Functor

theorem OMA.solution : type_of% @OMA.S_mo_504339.main := by
  intro C _
  refine ⟨(NatIso.ofComponents (fun F => ?_) ?_).symm⟩
  · refine NatIso.ofComponents (fun X => Equiv.toIso (yonedaEquiv.trans Equiv.ulift.symm)) ?_
    intro X Y f
    ext g
    apply ULift.ext
    exact (yonedaEquiv_naturality' g f).symm
  · intro F G f
    ext X g
    apply ULift.ext
    exact yonedaEquiv_comp g f
