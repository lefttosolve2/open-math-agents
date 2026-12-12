import OMAStatements.S_mse_3348395
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3348395.main := by
  intro p q hp hq hpq
  constructor
  · intro h
    have h' : (p : ℤ) * q = p + q + 1 := by linarith
    have h'' : p * q = p + q + 1 := by exact_mod_cast h'
    have hp2 := hp.two_le
    have hp3 : p < 3 := by
      by_contra hc
      push_neg at hc
      nlinarith [Nat.mul_le_mul_right q hc]
    have hp2' : p = 2 := by omega
    subst hp2'
    omega
  · rintro ⟨rfl, rfl⟩
    norm_num
