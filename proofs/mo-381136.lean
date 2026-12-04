import OMAStatements.S_mo_381136
import Mathlib

open OMA.S_mo_381136


theorem OMA.solution : type_of% @OMA.S_mo_381136.main := by
  intro n r hr
  have hr0 : r ≠ 0 := hr.ne'
  refine ⟨?_, fun u hu => by field_simp; ring⟩
  have h := (hasDerivAt_const (0:ℝ) (n:ℝ)).div ((hasDerivAt_id' (0:ℝ)).const_add r)
    (by show r + 0 ≠ 0; rw [add_zero]; exact hr0)
  exact h.congr_deriv (by ring)
