import OMAStatements.S_mse_3132005
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3132005.main := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_Ioc]
  constructor
  · rintro ⟨n, h1, h2⟩
    exact ⟨lt_of_lt_of_le (by positivity) h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h1
    exact ⟨n, hn.le, h2⟩
