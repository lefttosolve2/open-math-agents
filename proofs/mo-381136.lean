import OMAStatements.S_mo_381136
import Mathlib

open scoped BigOperators

 theorem OMA.solution : type_of% @OMA.S_mo_381136.main := by
  intro n r hr
  have hden : (r + (0 : ℝ)) ≠ 0 := by linarith
  have hd : HasDerivAt (fun u : ℝ => (n : ℝ) / (r + u))
      (-(n : ℝ) / r^2) 0 := by
    have h := (hasDerivAt_const (x := (0 : ℝ)) (c := (n : ℝ))).div
      ((hasDerivAt_const (x := (0 : ℝ)) (c := r)).add
        (hasDerivAt_id (x := (0 : ℝ)))) hden
    aesop
  refine ⟨hd, ?_⟩
  intro u hu
  field_simp
  ring
