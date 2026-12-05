import OMAStatements.S_mo_124612
import Mathlib

/-!
The derivative comes from the chain rule for `exp` applied to `s ↦ -b * s`.
For the growth rate, `|exp (-b t)| = exp (-b t)`, its log is `-b t`, and `-b t / t = -b`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t _
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_id' t).const_mul (-b)).exp
    convert h using 1
    ring
  · intro ht
    rw [abs_of_pos (Real.exp_pos _), Real.log_exp, mul_div_assoc, div_self ht, mul_one]
