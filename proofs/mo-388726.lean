import OMAStatements.S_mo_388726

theorem OMA.solution : type_of% @OMA.S_mo_388726.main := by
  intro C h f g hf hg hfC
  exact ComputablePred.rice C h hf hg hfC
