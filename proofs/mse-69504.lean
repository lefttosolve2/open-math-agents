import OMAStatements.S_mse_69504
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_69504.main := by
  have hu2 : ¬ IsUnit (2 : ZMod 6) := isUnit_iff_exists_inv.not.mpr (by decide)
  have hu4 : ¬ IsUnit (4 : ZMod 6) := isUnit_iff_exists_inv.not.mpr (by decide)
  refine ⟨ZMod 6, inferInstance, 2, ⟨by decide, hu2, ?_⟩, ?_⟩
  · have key : ∀ a b : ZMod 6, (∃ c, a * b = 2 * c) → (∃ c, a = 2 * c) ∨ (∃ c, b = 2 * c) := by decide
    intro a b hab
    exact key a b hab
  · intro h
    rcases h.isUnit_or_isUnit (show (2 : ZMod 6) = 2 * 4 by decide) with h1 | h1
    · exact hu2 h1
    · exact hu4 h1
