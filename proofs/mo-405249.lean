import OMAStatements.S_mo_405249
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405249.main := by
  intro c t x
  refine ⟨?_, ?_, by ring, by ring⟩
  · have h1 : HasDerivAt (fun s : ℝ => x - c * s) (-c) t := by
      simpa using ((hasDerivAt_id' t).const_mul c).const_sub x
    have h2 : HasDerivAt (fun s : ℝ => (x - c * s) ^ 2)
        ((2 : ℕ) * (x - c * t) ^ (2 - 1) * (-c)) t := h1.pow 2
    exact h2.congr_deriv (by simp; ring)
  · have h1 : HasDerivAt (fun y : ℝ => y - c * t) 1 x := by
      simpa using (hasDerivAt_id' x).sub_const (c * t)
    have h2 : HasDerivAt (fun y : ℝ => (y - c * t) ^ 2)
        ((2 : ℕ) * (x - c * t) ^ (2 - 1) * 1) x := h1.pow 2
    exact h2.congr_deriv (by simp)
