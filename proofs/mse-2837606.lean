import OMAStatements.S_mse_2837606
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2837606.main := by
  intro p h2 hm2 hneg
  obtain ⟨u, hu⟩ := Polynomial.sub_dvd_eval_sub 100 2 p
  obtain ⟨v, hv⟩ := Polynomial.sub_dvd_eval_sub 100 (-2) p
  omega
