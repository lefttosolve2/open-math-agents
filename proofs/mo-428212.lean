import OMAStatements.S_mo_428212
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_428212.main := by
  intro n _
  refine ⟨fun a b => ⟨b - a, by ring, fun c hc => by rw [← hc]; ring⟩, fun c => (Equiv.addRight c).bijective⟩
