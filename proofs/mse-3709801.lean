import OMAStatements.S_mse_3709801
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3709801.main := by
  intro G _ _ a b ha hb
  constructor
  · intro h
    obtain ⟨k, hk⟩ := ha
    obtain ⟨m, hm⟩ := hb
    have ea : (a ^ 2) ^ (k + 1) = a := by
      rw [← pow_mul, show 2 * (k + 1) = orderOf a + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
    have eb : (b ^ 2) ^ (m + 1) = b := by
      rw [← pow_mul, show 2 * (m + 1) = orderOf b + 1 by omega, pow_succ, pow_orderOf_eq_one, one_mul]
    have hc : Commute (a ^ 2) (b ^ 2) := h
    have h2 := hc.pow_pow (k + 1) (m + 1)
    rw [ea, eb] at h2
    exact h2
  · intro h
    exact (Commute.pow_pow (h : Commute a b) 2 2 : Commute (a ^ 2) (b ^ 2))
