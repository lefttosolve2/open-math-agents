import OMAStatements.S_mo_363250

theorem OMA.solution : type_of% @OMA.S_mo_363250.main :=
  fun _ _ _ _ _ _ μ _ L _ F s hF hsym hconv hlt =>
    MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hF hsym hconv hlt
