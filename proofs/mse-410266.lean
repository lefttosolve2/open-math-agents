import OMAStatements.S_mse_410266
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_410266.main := by
  intro h
  have h1 := h ⊥ Ideal.bot_isMaximal
  have h2 : Ideal.comap (Int.castRingHom ℚ) (⊥ : Ideal ℚ) = ⊥ := by
    ext n
    simp [Ideal.mem_comap]
  rw [h2] at h1
  exact Ring.ne_bot_of_isMaximal_of_not_isField h1 Int.not_isField rfl
