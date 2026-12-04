import OMAStatements.S_mo_301974
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301974.main := by
  refine ⟨fun x => Real.exp_pos _, fun x => by rw [Real.sin_add_two_pi], ?_,
    fun x => hasDerivAt_const x 1⟩
  have h : HasDerivAt (fun x : ℝ => Real.exp (-Real.sin x))
      (Real.exp (-Real.sin 0) * -Real.cos 0) 0 :=
    ((Real.hasDerivAt_sin 0).fun_neg).exp
  exact h.congr_deriv (by simp)
