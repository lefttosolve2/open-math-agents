import OMAStatements.S_mse_2928029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2928029.main := by
  intro h
  have hpos : ∀ q : ℚ, 0 < (fun x : ℝ => (x - Real.sqrt 2) ^ 2) (q : ℝ) := by
    intro q
    have hq : (q : ℝ) - Real.sqrt 2 ≠ 0 := sub_ne_zero.mpr (fun e => irrational_sqrt_two ⟨q, e⟩)
    show 0 < ((q : ℝ) - Real.sqrt 2) ^ 2
    positivity
  have h1 := h (fun x : ℝ => (x - Real.sqrt 2) ^ 2) (by fun_prop) hpos (Real.sqrt 2)
  simp at h1
