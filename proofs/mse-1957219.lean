import OMAStatements.S_mse_1957219
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1957219.main := by
  intro f hf x y
  by_cases h : Irrational (y - x)
  · rw [hf (y - x) x h]
    congr 1
    ring
  · unfold Irrational at h
    push_neg at h
    obtain ⟨q, hq⟩ := h
    have h2 : Irrational (y - x - Real.sqrt 2) := by
      rw [← hq]
      exact irrational_sqrt_two.ratCast_sub q
    calc f x = f (x + Real.sqrt 2) := hf _ _ irrational_sqrt_two
      _ = f (x + Real.sqrt 2 + (y - x - Real.sqrt 2)) := hf _ _ h2
      _ = f y := by congr 1; ring
