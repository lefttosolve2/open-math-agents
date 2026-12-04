import OMAStatements.S_mo_124612
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t _hb
  refine ⟨?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => -b * s) (-b) t := by
      simpa using (hasDerivAt_id t).const_mul (-b)
    have h2 := h1.exp
    exact h2.congr_deriv (by ring)
  · intro ht
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
    exact mul_div_cancel_right₀ _ ht
