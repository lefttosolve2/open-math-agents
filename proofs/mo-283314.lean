import OMAStatements.S_mo_283314

theorem OMA.solution : type_of% @OMA.S_mo_283314.main := by
  intro f fp w t fpp wp hf hfp hw
  refine ⟨fpp-(wp*f t+w t*fp t), ?_, ?_⟩
  · exact hfp.sub (hw.mul hf)
  · ring