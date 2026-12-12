import OMAStatements.S_mo_225699
import Mathlib

open OMA.S_mo_225699

theorem OMA.solution : type_of% @OMA.S_mo_225699.main := by
  intro p hp h7
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨s, hs⟩ := hodd
  have e1 : (p - 3) / 2 = s - 1 := by omega
  have e2 : p - 3 = 2 * (s - 1) := by omega
  have hs1 : 1 ≤ s := by omega
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, by omega, ?_⟩
  rw [e1, e2, hs]
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel, one_pow, mul_one]
  have : 2 * (t + 1) + 1 = 2 * t + 3 := by ring
  rw [this]
  ring
