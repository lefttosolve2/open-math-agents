import OMAStatements.S_mo_321898
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_321898.main := by
  intro X op opInv hsd hinv
  funext q
  rcases q with ⟨x, y, z⟩
  simp [OMA.S_mo_321898.oneT, OMA.S_mo_321898.T1,
    OMA.S_mo_321898.T, Function.comp_def]
  exact hsd x y z
