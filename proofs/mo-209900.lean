import OMAStatements.S_mo_209900
import Mathlib

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_209900.main := by
  intro F D g hD hF hUniform
  have h : HasDerivAt (abs : ℝ → ℝ) (g 0) 0 :=
    hasDerivAt_of_tendstoUniformlyOnFilter hUniform
      (Eventually.of_forall fun n => hD n.1 n.2) (Eventually.of_forall hF)
  exact not_differentiableAt_abs_zero h.differentiableAt
