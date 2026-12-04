import OMAStatements.S_mo_208168
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_208168.main := by
  intro n L h hh
  refine ⟨fun q => if q = 0 then id else fun _ => 0, fun _ => h, ?_, fun _ => hh, ?_⟩
  · intro q
    by_cases e : q = 0 <;> simp only [e, if_true, if_false]
    · exact LipschitzWith.id
    · exact (LipschitzWith.const 0).weaken (by simp)
  · intro x
    simp [ite_apply]
