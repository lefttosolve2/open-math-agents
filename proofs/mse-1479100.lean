import OMAStatements.S_mse_1479100
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1479100.main := by
  intro x h
  have hx : Odd x := by
    have he : Even (x ^ 2 - 5) := even_iff_two_dvd.mpr h
    rw [Int.even_sub, Int.even_pow] at he
    rcases Int.even_or_odd x with h1 | h1
    · exfalso
      obtain ⟨m, hm⟩ := he.mp ⟨h1, by norm_num⟩
      omega
    · exact h1
  obtain ⟨k, rfl⟩ := hx
  exact ⟨k ^ 2 + k - 1, by ring⟩
