import OMAStatements.S_mo_269368

/-
Credit: @MattGaiser. Kernel computation of the complete registered twenty-row
finite table. Statement: @Genbox, PR #85392. The original general counting
question is outside this registered target.
-/

theorem OMA.solution : type_of% @OMA.S_mo_269368.main := by
  decide +kernel
