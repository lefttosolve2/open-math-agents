import OMAStatements.S_mo_424176
import Mathlib

/-!
Derivatives of sin and cos are standard; positivity follows from sin x ≥ -1 and c > 1;
the identity uses exp(-s) * exp(s) = 1; periodicity is Real.sin_periodic.
-/

theorem OMA.solution : type_of% @OMA.S_mo_424176.main := by
  intro c hc
  refine ⟨fun x => ⟨Real.hasDerivAt_sin x, Real.hasDerivAt_cos x, ?_, ?_⟩, Real.sin_periodic⟩
  · have h1 := Real.neg_one_le_sin x
    have h2 := Real.exp_pos (-Real.sin x)
    have h3 : 0 < c + Real.sin x := by linarith
    positivity
  · have h : Real.exp (-Real.sin x) * Real.exp (Real.sin x) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linear_combination (c + Real.sin x) * h
