import OMAStatements.S_mo_283314

-- Proof against a statement another account has sent (pull request 158214); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283314.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_283314.main := by
  intro f fp w t fpp wp hf hfp hw
  refine ⟨fpp - (wp * f t + w t * fp t), hfp.sub (hw.mul hf), by ring⟩
