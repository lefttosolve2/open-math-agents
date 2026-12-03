import OMAStatements.S_mo_209900

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_209900.main := by
  intro F D g hF hlim h
  exact not_differentiableAt_abs_zero
    (hasDerivAt_of_tendstoUniformlyOnFilter h
      (Eventually.of_forall fun p => hF p.1 p.2) (Eventually.of_forall hlim)).differentiableAt
