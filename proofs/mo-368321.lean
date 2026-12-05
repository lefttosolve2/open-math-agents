import OMAStatements.S_mo_368321

theorem OMA.solution : type_of% @OMA.S_mo_368321.main := by
  intro f g T x t b hf hg ht hT
  refine ⟨by simpa only [ht] using hT.exp, ?_⟩
  convert (hf x).exp.mul hg using 1 <;> first | rfl | ring
