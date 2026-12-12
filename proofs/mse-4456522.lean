import OMAStatements.S_mse_4456522
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4456522.main := by
  intro x
  refine ⟨⌈x⌉, ⟨Int.le_ceil x, ?_⟩, ?_⟩
  · have := Int.ceil_lt_add_one x
    linarith
  · rintro m ⟨h1, h2⟩
    exact (Int.ceil_eq_iff.mpr ⟨by linarith, h1⟩).symm
