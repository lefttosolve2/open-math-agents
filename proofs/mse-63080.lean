import OMAStatements.S_mse_63080
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_63080.main := by
  intro N
  refine ⟨35 * N + 6, by omega, by omega, by omega, ?_⟩
  intro h
  have h7 : 7 ∣ 12 * (35 * N + 6) + 5 := ⟨60 * N + 11, by ring⟩
  have := Nat.Prime.eq_one_or_self_of_dvd h 7 h7
  omega
