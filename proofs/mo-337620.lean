import OMAStatements.S_mo_337620
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  constructor
  · intro hd h
    have e : OMA.S_mo_337620.transform b d d = 0 := by
      simp only [OMA.S_mo_337620.transform, h]
      simp
    refine ⟨e, fun hinj => hd (hinj (e.trans ?_))⟩
    simp [OMA.S_mo_337620.transform]
  · intro h
    simp only [OMA.S_mo_337620.transform, h]
    abel
