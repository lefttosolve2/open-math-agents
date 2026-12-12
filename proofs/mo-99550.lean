import OMAStatements.S_mo_99550
open OMA.S_mo_99550
theorem OMA.solution : type_of% @OMA.S_mo_99550.main := by
  refine ⟨fun p q _ _ _ _ hn => hn (by omega), by decide, ?_, ?_, ?_⟩ <;>
    norm_num [omegaOne, Prod.smul_mk, nsmul_eq_mul, dimB2]
