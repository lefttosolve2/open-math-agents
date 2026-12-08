import OMAStatements.S_mse_43327
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_43327.main := by
  have L1 : ∀ t : ℕ, 7 ^ (2 * t + 1) % 4 = 3 := by
    intro t
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have L2 : ∀ q : ℕ, 7 ^ (4 * q + 3) % 10 = 3 := by
    intro q
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hodd : Odd (7 ^ (7 ^ 7)) := Odd.pow ⟨3, by norm_num⟩
  obtain ⟨t, ht⟩ := hodd
  have he : 7 ^ (7 ^ (7 ^ 7)) % 4 = 3 := by
    rw [ht]
    exact L1 t
  have hd := Nat.div_add_mod (7 ^ (7 ^ (7 ^ 7))) 4
  rw [he] at hd
  rw [← hd]
  exact L2 _
