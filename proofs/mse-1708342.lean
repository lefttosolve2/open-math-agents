import OMAStatements.S_mse_1708342
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1708342.main := by
  constructor
  · rintro ⟨a, b, h⟩
    omega
  · intro m hm
    by_contra hlt
    push_neg at hlt
    apply hm
    exact ⟨(m - 11 * ((2 * m) % 7)) / 7, (2 * m) % 7, by omega⟩
