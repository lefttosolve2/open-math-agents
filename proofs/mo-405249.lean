import OMAStatements.S_mo_405249
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_405249.main := by
  intro c t x
  refine ⟨?_, ?_, by ring, by ring⟩
  · have h1 : HasDerivAt (fun s : ℝ => x - c * s) (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x
    have := h1.pow 2
    exact this.congr_deriv (by simp; ring)
  · have h1 : HasDerivAt (fun y : ℝ => y - c * t) 1 x := (hasDerivAt_id x).sub_const _
    have := h1.pow 2
    exact this.congr_deriv (by simp)
