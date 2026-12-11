import OMAStatements.S_mse_370265
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_370265.main := by
  intro G _ h
  haveI : Finite G := Nat.finite_of_card_ne_zero (by omega)
  haveI := Fintype.ofFinite G
  have hc : Fintype.card G = 6 := by rw [← Nat.card_eq_fintype_card]; exact h
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card 2 (by rw [hc]; norm_num)
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hc]; norm_num)
  refine ⟨a * b, ?_⟩
  rw [(Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha, hb]; norm_num), ha, hb]
