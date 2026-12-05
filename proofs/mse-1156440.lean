import OMAStatements.S_mse_1156440
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1156440.main := by
  intro k hk
  constructor
  · obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = 2 * m := ⟨2 ^ (k - 1), by rw [← pow_succ']; congr 1; omega⟩
    rw [hm, pow_mul, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod]
    norm_num
  · rintro ⟨i, rfl⟩
    have h3 : 2 ^ (2 * i + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    obtain ⟨j, hj⟩ : ∃ j, 2 ^ (2 * i + 1) = 3 * j + 2 := ⟨2 ^ (2 * i + 1) / 3, by omega⟩
    rw [hj, pow_add, pow_mul, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
