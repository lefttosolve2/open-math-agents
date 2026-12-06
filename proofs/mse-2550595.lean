import OMAStatements.S_mse_2550595
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2550595.main := by
  intro G _ a b h
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_inf] at hx
  have h1 := orderOf_dvd_of_mem_zpowers hx.1
  have h2 := orderOf_dvd_of_mem_zpowers hx.2
  have h3 : Nat.Coprime (orderOf x) (orderOf x) := Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right h2 h)
  rw [Nat.coprime_self] at h3
  rw [Subgroup.mem_bot]
  exact orderOf_eq_one_iff.mp h3
