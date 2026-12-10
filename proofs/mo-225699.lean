import OMAStatements.S_mo_225699
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_225699.main := by
  intro p hp h7
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by omega, ?_⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hodd
  have h1 : p - 3 = 2 * (m - 1) := by omega
  have h2 : (p - 3) / 2 = m - 1 := by omega
  have h3 : p = (m - 1) * 2 + 3 := by omega
  rw [h2, h1, h3]
  simp only [one_pow, mul_one]
  rw [pow_add, pow_mul, mul_pow, ← pow_mul]
  ring
