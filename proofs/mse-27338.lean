import OMAStatements.S_mse_27338
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_27338.main := by
  intro p hp h3 a
  haveI := Fact.mk hp
  obtain ⟨m, hm⟩ : ∃ m, p = 3 * m + 2 := ⟨p / 3, by omega⟩
  refine ⟨a ^ (2 * m + 1), ?_⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [← pow_mul]
  by_cases ha : (a : ZMod p) = 0
  · rw [ha]
    simp
  · have hf := ZMod.pow_card_sub_one_eq_one ha
    have e : (2 * m + 1) * 3 = (p - 1) * 2 + 1 := by omega
    rw [e, pow_succ, pow_mul, hf, one_pow, one_mul]
