import OMAStatements.S_mo_283314

-- Problem: Factorization of linear ordinary differential operators
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_283314.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_283314.main := by
  intro f fp w t fpp wp hf hfp hw
  have hq : HasDerivAt (fun s => fp s - w s * f s) (fpp - (wp * f t + w t * fp t)) t :=
    hfp.sub (hw.mul hf)
  exact ⟨fpp - (wp * f t + w t * fp t), hq, by ring⟩
