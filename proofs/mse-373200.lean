import OMAStatements.S_mse_373200
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_373200.main := by
  intro A R S hR hS hc x y z h12 h34
  obtain ⟨w1, h1, h2⟩ := h12
  obtain ⟨w2, h3, h4⟩ := h34
  obtain ⟨v, h5, h6⟩ := hc w1 w2 ⟨y, h2, h3⟩
  exact ⟨v, hS _ _ _ h1 h5, hR _ _ _ h6 h4⟩
