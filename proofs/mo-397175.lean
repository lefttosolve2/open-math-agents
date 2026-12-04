import OMAStatements.S_mo_397175

open OMA.S_mo_397175 in
theorem OMA.solution : type_of% @OMA.S_mo_397175.main := by
  intro d k A D hD h
  constructor
  · intro hDc
    apply h.mp
    have hcont : Continuous (fun V : unitaries d => tensorPower k V.val) := by
      refine continuous_pi fun a => continuous_pi fun b => ?_
      exact continuous_finsetProd _ fun r _ =>
        (continuous_apply (b r)).comp ((continuous_apply (a r)).comp continuous_subtype_val)
    have hclosed : IsClosed {V : unitaries d | Commute A (tensorPower k V.val)} :=
      isClosed_eq (continuous_const.matrix_mul hcont) (hcont.matrix_mul continuous_const)
    have hsub : D ⊆ {V : unitaries d | Commute A (tensorPower k V.val)} := fun V hV => hDc V hV
    intro V
    exact hclosed.closure_subset_iff.mpr hsub (hD.closure_eq ▸ Set.mem_univ V)
  · intro hA V _
    exact h.mpr hA V
