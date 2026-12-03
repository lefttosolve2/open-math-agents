import OMAStatements.S_mse_135461
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_135461.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact ⟨by show (0 : ℝ) ≤ (x + 1) / 2; linarith [hx.1], by show (x + 1) / 2 ≤ (1 : ℝ); linarith [hx.2]⟩
  · intro x _ y _ h
    have h' : (x + 1) / 2 = (y + 1) / 2 := h
    linarith
  · intro y hy
    exact ⟨2 * y - 1, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by show (2 * y - 1 + 1) / 2 = y; ring⟩
