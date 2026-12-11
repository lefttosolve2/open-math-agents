import OMAStatements.S_mse_304436
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_304436.main := by
  rintro S ⟨c, hc⟩ h a ha b hb
  have h0 : (0 : ℤ) ∈ S := by simpa using h c hc c hc
  have hn : -b ∈ S := by simpa using h 0 h0 b hb
  simpa using h a ha (-b) hn
