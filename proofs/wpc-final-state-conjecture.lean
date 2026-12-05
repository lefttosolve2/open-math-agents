import OMAStatements.S_wpc_final_state_conjecture
import Mathlib

open OMA.S_wpc_final_state_conjecture in
theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_final_state_conjecture.main) := by
  intro h
  obtain ⟨_, hs, _⟩ := h ⟨Unit, fun _ => True, fun _ => True, fun _ => True, fun _ _ => False⟩ ()
    ⟨trivial, trivial, trivial⟩
  exact hs
