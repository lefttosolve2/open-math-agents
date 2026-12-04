import OMAStatements.S_mo_124612
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t hb
  refine ⟨?_, fun ht => ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => -b*s) (-b) t := by
      simpa using (hasDerivAt_id t).const_mul (-b)
    have := h1.exp
    convert this using 1
    ring
  · rw [abs_of_pos (Real.exp_pos _), Real.log_exp]
    field_simp
