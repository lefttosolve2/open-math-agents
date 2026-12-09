import OMAStatements.S_mse_1581626
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1581626.main := by
  intro G _ _ h
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 3 (by rw [h]; norm_num)
  exact ⟨Subgroup.zpowers g, by rw [Nat.card_zpowers, hg]⟩
