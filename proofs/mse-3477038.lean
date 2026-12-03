import OMAStatements.S_mse_3477038
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3477038.main := by
  intro G _ _ hc
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h : 5 ∣ Fintype.card G := by rw [hc]; norm_num
  exact exists_prime_orderOf_dvd_card 5 h
