import OMAStatements.S_mo_209900
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_209900.main := by
  intro F D g hF hlim hunif
  have h : HasDerivAt (fun x : ℝ => |x|) (g 0) 0 :=
    hasDerivAt_of_tendstoUniformlyOnFilter (f := F) (f' := D) (g := fun x : ℝ => |x|) (g' := g)
      hunif (Filter.Eventually.of_forall fun n => hF n.1 n.2)
      (Filter.Eventually.of_forall fun y => hlim y)
  exact not_differentiableAt_abs_zero h.differentiableAt
