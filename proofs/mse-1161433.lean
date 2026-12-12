import OMAStatements.S_mse_1161433
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1161433.main := by
  intro p q hp hq hp3 hq3
  have key : ∀ r : ℕ, r.Prime → 3 < r → r ^ 4 % 48 = 1 := by
    intro r hr h3
    have hodd : r % 2 = 1 := hr.eq_two_or_odd.resolve_left (by omega)
    have h3' : r % 3 ≠ 0 := fun h0 => by
      have := hr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)
      omega
    have hlt := Nat.mod_lt r (by norm_num : 48 > 0)
    rw [Nat.pow_mod]
    interval_cases hm : r % 48 <;> first | omega | norm_num
  have h1 := key p hp hp3
  have h2 := key q hq hq3
  rw [← Nat.cast_pow, ← Nat.cast_pow]
  omega
