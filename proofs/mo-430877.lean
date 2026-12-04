import OMAStatements.S_mo_430877
import Mathlib

open MeasureTheory

 theorem OMA.solution : type_of% @OMA.S_mo_430877.main := by
  constructor
  · intro t
    refine ⟨Real.cos_sq_add_sin_sq t, ?_, ?_⟩
    · simpa using (Real.hasDerivAt_cos t)
    · simpa using (Real.hasDerivAt_sin t)
  · have h : (fun t : ℝ => Real.sqrt ((-Real.sin t)^2 + (Real.cos t)^2)) = (fun _ => (1 : ℝ)) := by
      funext t
      rw [show (-Real.sin t)^2 + (Real.cos t)^2 = 1 by
        nlinarith [Real.sin_sq_add_cos_sq t]]
      norm_num
    rw [h, intervalIntegral.integral_const]
    simp
