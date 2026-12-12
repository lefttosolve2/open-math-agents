import OMAStatements.S_mse_1777741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1777741.main := by
  intro K _ m f g _ hf hg h
  have hlt : (f - g).degree < m.degree :=
    lt_of_le_of_lt (Polynomial.degree_sub_le f g) (max_lt hf hg)
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt h hlt)
