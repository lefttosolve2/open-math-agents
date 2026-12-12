import OMAStatements.S_mo_82856
open OMA.S_mo_82856
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82856.main) := fun h =>
  absurd (h 3 3 (by decide) (by decide) (Finset.univ.filter fun c => wt c = 2) (by decide +kernel)
    (by decide +kernel)) (by decide +kernel)
