import OMAStatements.S_mo_208168
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208168.main := by
  intro n L h hh
  refine ⟨fun q => if q = 0 then id else fun _ => 0,
    fun q p => if q = 0 then h p else fun _ => 0, ?_, ?_, ?_⟩
  · intro q
    dsimp only
    split_ifs
    · exact LipschitzWith.id
    · exact LipschitzWith.const' 0
  · intro q p
    dsimp only
    split_ifs
    · exact hh p
    · exact LipschitzWith.const' 0
  · intro x
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero]
