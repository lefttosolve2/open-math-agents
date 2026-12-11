import OMAStatements.S_mo_321023
open OMA.S_mo_321023
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321023.main) := fun h =>
  absurd (Subgroup.mem_center_iff.1 ((h (Equiv.Perm (Fin 3)) 6 (by norm_num) (Equiv.swap 0 1)).mp (by decide +kernel)).1
    (Equiv.swap 1 2)) (by decide +kernel)
