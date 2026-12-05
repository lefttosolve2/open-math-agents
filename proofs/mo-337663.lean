import OMAStatements.S_mo_337663
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337663.main := by
  refine ⟨?_, ?_, by norm_num⟩
  · intro x y
    have h (z : ℝ) : deriv (fun t : ℝ => -t) z = -1 :=
      (hasDerivAt_id z).neg.deriv
    simp [h] <;> norm_num
  · intro x y u v _ ht
    linear_combination -ht
