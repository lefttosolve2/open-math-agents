import OMAStatements.S_mo_337620

namespace OMA.P_mo_337620

open OMA.S_mo_337620

theorem solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  constructor
  · intro hd hbdd
    have htd : transform b d d = 0 := by
      simp [transform, hbdd]
    refine ⟨htd, fun hinj => ?_⟩
    have ht0 : transform b d 0 = 0 := by simp [transform]
    exact hd (hinj (htd.trans ht0.symm))
  · intro hbdd
    rw [transform, hbdd]
    module

end OMA.P_mo_337620

theorem OMA.solution : type_of% @OMA.S_mo_337620.main :=
  OMA.P_mo_337620.solution
