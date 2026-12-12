import OMAStatements.S_mo_322037

/-! Specialize the proposed bound at a two-point support and evaluate the quadratic form.
Based on the earlier proof in the Left to Solve repository. -/
open OMA.S_mo_322037

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_322037.main) := by
  push Not
  refine ⟨5, 4, by decide, by decide, fun i => if i.val < 3 then 0 else 1/2, ?_, ?_, ?_⟩ <;>
    norm_num [Fin.forall_fin_succ, quadratic, Fin.sum_univ_succ, Finset.sum_range_succ]
