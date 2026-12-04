import OMAStatements.S_mse_298234
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_298234.main := by
  rintro k hk ⟨r, hr⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h9 : 10 ^ j % 9 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  have h4 : (10 ^ (j + 2) - 1) / 9 % 4 = 3 := by
    rw [pow_succ, pow_succ]
    omega
  rw [hr] at h4
  have hm : r * r % 4 = (r % 4) * (r % 4) % 4 := Nat.mul_mod _ _ _
  have hr4 : r % 4 = 0 ∨ r % 4 = 1 ∨ r % 4 = 2 ∨ r % 4 = 3 := by omega
  rcases hr4 with h | h | h | h <;> rw [h] at hm <;> omega
