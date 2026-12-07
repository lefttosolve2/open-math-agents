import OMAStatements.S_mo_195056
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_195056.main) := by
  intro h
  obtain ⟨γ, hγ⟩ := h Unit 0 0 (fun _ => 1) (by funext s; simp [OMA.S_mo_195056.cup])
  have := congrFun hγ (ContinuousMap.const _ ())
  simp [OMA.S_mo_195056.cup] at this
