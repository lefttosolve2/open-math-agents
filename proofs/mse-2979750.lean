import OMAStatements.S_mse_2979750
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2979750.main := by
  intro x
  constructor
  · intro h
    rcases abs_cases (x - 1) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] at h <;> constructor <;> nlinarith [sq_nonneg x]
  · rintro ⟨h0, h1⟩
    rw [abs_of_nonpos (by linarith)]
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
