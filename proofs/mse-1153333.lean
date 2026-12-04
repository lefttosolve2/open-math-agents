import OMAStatements.S_mse_1153333
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1153333.main := by
  intro n _ hp
  have e : 8 ^ n = 4096 ^ (n / 4) * 8 ^ (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4]
    rw [pow_add, pow_mul]
    norm_num
  have hA : 4096 ^ (n / 4) % 195 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h <;>
    rw [h] at e <;> norm_num at e
  · have := hp.eq_one_or_self_of_dvd 3 (by omega)
    omega
  · have := hp.eq_one_or_self_of_dvd 13 (by omega)
    omega
  · have := hp.eq_one_or_self_of_dvd 3 (by omega)
    omega
  · have := hp.eq_one_or_self_of_dvd 5 (by omega)
    omega
