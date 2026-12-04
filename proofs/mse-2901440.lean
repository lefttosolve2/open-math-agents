import OMAStatements.S_mse_2901440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2901440.main := by
  intro a b c _ hb hc h
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  by_cases hd : (b : ℚ) + c ^ 2 = 0
  · rw [hd, div_zero, eq_comm, div_eq_zero_iff] at h
    rcases h with h | h
    · have i1 : a + c ^ 2 = 0 := by exact_mod_cast h
      have i2 : b + c ^ 2 = 0 := by exact_mod_cast hd
      rcases le_or_gt c 0 with hc0 | hc0 <;> nlinarith
    · exact absurd h hbq
  · rw [div_eq_div_iff hd hbq] at h
    have h' : (c : ℚ) ^ 2 * (a + b + c ^ 2) = 0 := by linear_combination -h
    have hc2 : (c : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hc)
    have hs : (a : ℚ) + b + c ^ 2 = 0 := (mul_eq_zero.mp h').resolve_left hc2
    have hz : a + b + c ^ 2 = 0 := by exact_mod_cast hs
    rcases le_or_gt c 0 with hc0 | hc0 <;> nlinarith
