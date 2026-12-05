import OMAStatements.S_mo_354730
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_354730.main := by
  refine ⟨by simp, fun s t => by rw [neg_add, Real.exp_add], fun t => ?_, fun t ht => ⟨Real.exp_pos _, ?_⟩⟩
  · exact ((hasDerivAt_neg t).exp).congr_deriv (by ring)
  · have := Real.exp_lt_exp.mpr (show -t < 0 by linarith)
    rwa [Real.exp_zero] at this
