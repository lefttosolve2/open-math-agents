import OMAStatements.S_mse_339372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_339372.main := by
  intro x
  tfae_have 1 → 2 := by
    rintro ⟨q, hq⟩
    exact ⟨q / 2, by rw [hq]; push_cast; ring⟩
  tfae_have 2 → 3 := by
    rintro ⟨q, hq⟩
    exact ⟨6 * q - 1, by push_cast; rw [← hq]; ring⟩
  tfae_have 3 → 1 := by
    rintro ⟨q, hq⟩
    exact ⟨(q + 1) / 3, by push_cast; rw [← hq]; ring⟩
  tfae_finish
