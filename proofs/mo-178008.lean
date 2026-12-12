import OMAStatements.S_mo_178008
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_178008.main := by
  intro s hs hzeros
  have hz : riemannZeta s = 0 := by
    apply Complex.ext
    · exact hzeros.1
    · exact hzeros.2
  exact (riemannZeta_ne_zero_of_one_lt_re hs) hz
