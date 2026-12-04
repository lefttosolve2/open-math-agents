import OMAStatements.S_mse_3106006
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3106006.main := by
  intro k a b c h
  have cube : ∀ x : ℕ, x ^ 3 % 9 = 0 ∨ x ^ 3 % 9 = 1 ∨ x ^ 3 % 9 = 8 := by
    intro x
    rw [Nat.pow_mod]
    have hr := Nat.mod_lt x (show 9 > 0 by norm_num)
    generalize x % 9 = r at hr ⊢
    interval_cases r <;> decide
  have rhs : 2018 ^ (6 * k + 2) % 9 = 4 := by
    have e : 2018 ^ (6 * k + 2) = 2018 ^ 2 * (2018 ^ 6) ^ k := by
      rw [← pow_mul, ← pow_add]
      ring_nf
    rw [e, Nat.mul_mod, Nat.pow_mod (2018 ^ 6) k 9]
    norm_num
  have ha := cube a
  have hb := cube b
  have hc := cube c
  generalize a ^ 3 = A at h ha
  generalize b ^ 3 = B at h hb
  generalize c ^ 3 = C at h hc
  generalize 2018 ^ (6 * k + 2) = R at h rhs
  omega
