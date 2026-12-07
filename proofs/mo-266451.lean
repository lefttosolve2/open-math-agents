import OMAStatements.S_mo_266451

open OMA.S_mo_266451

theorem OMA.solution : type_of% @OMA.S_mo_266451.main := fun ⟨f, hf⟩ => by
  have := hf [0, 0] [-1]
  rw [← show cohom [1] = cohom [0, 0] by decide, hf] at this
  revert this; decide
