import OMAStatements.S_mse_1510852
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1510852.main := by
  intro G _ _ hc _
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 5 (by rw [hc]; norm_num)
  exact ⟨g, hg⟩
