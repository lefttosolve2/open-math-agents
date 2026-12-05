import OMAStatements.S_mse_567482
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_567482.main := by
  intro p hp hp2 a b ha hb
  haveI := Fact.mk hp
  have key : ∀ c : ZMod p, orderOf c = p - 1 → c ≠ 0 ∧ c ^ (p / 2) = -1 := by
    intro c hc
    have hpow : c ^ (p - 1) = 1 := by
      rw [← hc]
      exact pow_orderOf_eq_one c
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_pow (by have := hp.two_le; omega)] at hpow
      exact zero_ne_one hpow
    refine ⟨hc0, ?_⟩
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hc0 with h | h
    · exfalso
      have hd := orderOf_dvd_of_pow_eq_one h
      rw [hc] at hd
      have h3 : 3 ≤ p := by have := hp.two_le; omega
      have := Nat.le_of_dvd (by omega) hd
      omega
    · exact h
  obtain ⟨ha0, ha1⟩ := key a ha
  obtain ⟨hb0, hb1⟩ := key b hb
  rw [ZMod.euler_criterion p (mul_ne_zero ha0 hb0), mul_pow, ha1, hb1]
  norm_num
