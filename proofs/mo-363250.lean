import OMAStatements.S_mo_363250

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_363250.main := by
  intro E _ _ _ _ _ μ _ L _ F s hF hs hconv hvol
  exact exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hF hs hconv hvol
