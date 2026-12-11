import OMAStatements.S_mse_2025480
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2025480.main := by
  intro z w h
  have hn := Complex.normSq_add z w
  rw [h] at hn
  have e2 : ∀ u : ℂ, ‖u‖ ^ 2 = Complex.normSq u := fun u => (Complex.normSq_eq_norm_sq u).symm
  have e4 : ∀ u : ℂ, ‖u‖ ^ 4 = Complex.normSq u ^ 2 := fun u => by rw [← e2]; ring
  rw [e4, e4, e4, e2, e2, hn]
  ring
