import OMAStatements.S_mo_290245
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290245.main) := by
  intro h
  have hl : OMA.S_mo_290245.line 1 1 0 0 = fun x => -x := by
    funext x
    simp [OMA.S_mo_290245.line]
  have h1 := h 1 1 0 0 0 0 1 0 (by norm_num) (by norm_num) 0 (by norm_num)
  rw [hl] at h1
  have hd : deriv (fun x : ℝ => -x) 0 = -1 := (hasDerivAt_id' (0:ℝ)).neg.deriv
  rw [hd] at h1
  norm_num at h1
