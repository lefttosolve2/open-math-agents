import OMAStatements.S_mse_2472778
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2472778.main := by
  intro x h
  rcases Int.even_or_odd x with hx | hx
  · exfalso
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨m, hm⟩ := h
    have h7 : (2 : ℤ) ∣ 7 := ⟨m - 2 * k ^ 2 + 2 * k, by linear_combination hm⟩
    omega
  · exact hx
