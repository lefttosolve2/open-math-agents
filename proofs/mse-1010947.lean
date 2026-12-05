import OMAStatements.S_mse_1010947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1010947.main := by
  intro K _ p f g hf hg h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  have hd : (f - g).degree < p.degree := lt_of_le_of_lt (Polynomial.degree_sub_le f g) (max_lt hf hg)
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt h hd)
