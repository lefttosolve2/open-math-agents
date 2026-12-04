import OMAStatements.S_mo_199848
import Mathlib

/- `u` is affine in `t` and in `x`. -/
theorem OMA.solution : type_of% @OMA.S_mo_199848.main := by
  intro p b s t x
  refine ⟨by simp [OMA.S_mo_199848.u], ?_, ?_⟩
  · have h := ((hasDerivAt_id t).const_mul (s * Real.sqrt (1 + p ^ 2))).const_add (p * x + b)
    simpa [OMA.S_mo_199848.u] using h
  · have h := (((hasDerivAt_id x).const_mul p).add_const b).add_const
      (s * Real.sqrt (1 + p ^ 2) * t)
    simpa [OMA.S_mo_199848.u] using h
