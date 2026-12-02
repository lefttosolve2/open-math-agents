import OMAStatements.S_oeis_a140462
import Mathlib

namespace OMA.P_oeis_a140462
open OMA.S_oeis_a140462 PowerSeries

theorem rec8 (n : ℕ) : a (n + 8) - 2 * a (n + 7) + a (n + 6) - 2 * a (n + 5) + 4 * a (n + 4)
    - 2 * a (n + 3) + a (n + 2) - 2 * a (n + 1) + a n = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 3 ∧ n = 3 * q + r := ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 3).symm⟩
  have d3 : ∀ q r j : ℕ, (3 * q + r + j) / 3 = q + (r + j) / 3 := by omega
  have m3 : ∀ q r j : ℕ, (3 * q + r + j) % 3 = (r + j) % 3 := by omega
  have d0 : ∀ q r : ℕ, (3 * q + r) / 3 = q + r / 3 := by omega
  have m0 : ∀ q r : ℕ, (3 * q + r) % 3 = r % 3 := by omega
  interval_cases r <;> (simp only [a, d3, m3, d0, m0]; norm_num; ring)

end OMA.P_oeis_a140462

open OMA.P_oeis_a140462 OMA.S_oeis_a140462 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a140462.main := by
  have hL : (mk a * ((X - 1) ^ 4 * (X ^ 2 + X + 1) ^ 2) : PowerSeries ℚ) =
      mk a - C (2 : ℚ) * (mk a * X ^ 1) + mk a * X ^ 2 - C (2 : ℚ) * (mk a * X ^ 3)
      + C (4 : ℚ) * (mk a * X ^ 4) - C (2 : ℚ) * (mk a * X ^ 5) + mk a * X ^ 6
      - C (2 : ℚ) * (mk a * X ^ 7) + mk a * X ^ 8 := by
    simp only [map_ofNat]; ring
  have hR : (X ^ 3 * (X ^ 3 + 2 * X ^ 2 + X + 1) : PowerSeries ℚ) =
      X ^ 3 + X ^ 4 + C (2 : ℚ) * X ^ 5 + X ^ 6 := by
    simp only [map_ofNat]; ring
  rw [hL, hR]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals try (norm_num [a]; done)
  have h := rec8 n
  rw [show n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = n + 8 by omega]
  simp only [show n + 8 - 1 = n + 7 by omega, show n + 8 - 2 = n + 6 by omega,
    show n + 8 - 3 = n + 5 by omega, show n + 8 - 4 = n + 4 by omega,
    show n + 8 - 5 = n + 3 by omega, show n + 8 - 6 = n + 2 by omega,
    show n + 8 - 7 = n + 1 by omega, show n + 8 - 8 = n by omega,
    if_pos (show 1 ≤ n + 8 by omega), if_pos (show 2 ≤ n + 8 by omega),
    if_pos (show 3 ≤ n + 8 by omega), if_pos (show 4 ≤ n + 8 by omega),
    if_pos (show 5 ≤ n + 8 by omega), if_pos (show 6 ≤ n + 8 by omega),
    if_pos (show 7 ≤ n + 8 by omega), if_pos (show 8 ≤ n + 8 by omega),
    if_neg (show n + 8 ≠ 3 by omega), if_neg (show n + 8 ≠ 4 by omega),
    if_neg (show n + 8 ≠ 6 by omega), coeff_C, if_neg (show n + 3 ≠ 0 by omega)]
  linarith
