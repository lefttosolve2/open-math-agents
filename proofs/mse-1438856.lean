import OMAStatements.S_mse_1438856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1438856.main := by
  intro x y
  first
    | (have h := abs_abs_sub_abs_le_abs_sub x (-y)
       simpa [sub_neg_eq_add, abs_neg] using h)
    | (rw [abs_le]
       constructor <;> rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases y with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rcases abs_cases (x + y) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith)
