import OMAStatements.S_mo_381136
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381136.main := by
  intro n r hr
  have hr' : r ≠ 0 := hr.ne'
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun u : ℝ => r + u) 1 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_add r
    have hne : (fun u : ℝ => r + u) 0 ≠ 0 := by simpa using hr'
    have h2 := (hasDerivAt_const (0:ℝ) (n:ℝ)).div h1 hne
    refine h2.congr_deriv ?_
    simp
  · intro u hu
    field_simp
    ring
