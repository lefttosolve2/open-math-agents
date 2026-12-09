import OMAStatements.S_mo_510714
open CategoryTheory OMA.S_mo_510714
theorem OMA.solution : type_of% @OMA.S_mo_510714.main := by
  intros
  simp [generators,cogenerators,witnessSources,witnessTargets,distinctPairs,isSeparator_def,isCoseparator_def,Finset.mem_inf,Sigma.forall,← not_forall,not_imp_not]
