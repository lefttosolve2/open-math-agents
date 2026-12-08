import OMAStatements.S_mse_1191337
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1191337.main := by
  refine ⟨844, by norm_num, ?_⟩
  intro i hi
  interval_cases i
  · exact fun h => absurd (Nat.isUnit_iff.mp (h 2 ⟨211, by norm_num⟩)) (by norm_num)
  · exact fun h => absurd (Nat.isUnit_iff.mp (h 13 ⟨5, by norm_num⟩)) (by norm_num)
  · exact fun h => absurd (Nat.isUnit_iff.mp (h 3 ⟨94, by norm_num⟩)) (by norm_num)
  · exact fun h => absurd (Nat.isUnit_iff.mp (h 11 ⟨7, by norm_num⟩)) (by norm_num)
  · exact fun h => absurd (Nat.isUnit_iff.mp (h 2 ⟨212, by norm_num⟩)) (by norm_num)
