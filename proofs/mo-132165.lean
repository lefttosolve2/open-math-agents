import OMAStatements.S_mo_132165
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132165.main := by
  intro E _ _ _ _ _ _ μ _ L _ _ F s hF h1 h2 h3 h4
  exact MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure hF h1 h2 h3 h4
