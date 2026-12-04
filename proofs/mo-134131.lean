import OMAStatements.S_mo_134131
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_134131.main := by
  intro x y h hx
  have h1 : 1 + x ≠ 0 := by
    intro h'; apply hx; linarith
  have h2 : (1 + x) ^ 2 + y ^ 2 = 2 * (1 + x) := by linear_combination h
  refine ⟨y / (1 + x), ?_, ?_⟩
  · have h3 : 1 + (y / (1 + x)) ^ 2 = 2 / (1 + x) := by
      field_simp; linear_combination h2
    rw [h3]; field_simp; linear_combination h
  · have h3 : 1 + (y / (1 + x)) ^ 2 = 2 / (1 + x) := by
      field_simp; linear_combination h2
    rw [h3]; field_simp
