import OMAStatements.S_mo_203931

open OMA.S_mo_203931

theorem OMA.solution : type_of% @OMA.S_mo_203931.main := by
  intro X Y Z U f g y
  constructor
  · intro p
    exact Prod.ext p.property rfl
  · intro w t h
    have hf : f w.val.1 = t := congrArg Prod.fst h
    have hy : y w.val.2 = t := congrArg Prod.snd h
    refine ⟨⟨w.val, hf.trans hy.symm⟩, ⟨rfl, hy⟩, ?_⟩
    intro p hp
    exact Subtype.ext hp.1
