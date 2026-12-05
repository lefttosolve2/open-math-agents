import OMAStatements.S_oeis_a271480
import Mathlib

open OMA.S_oeis_a271480
open PowerSeries

def S8N (n : ℕ) : ℤ :=
  93 + 3 * (-1) ^ n + 88 * (n : ℤ) + 4 * (n : ℤ) ^ 2 + 8 * (n : ℤ) ^ 3 + 2 * (n : ℤ) ^ 4

theorem S8_small : ∀ r : ℕ, r < 96 → S8N r % 96 = 0 := by
  intro r hr
  interval_cases r <;> norm_num [S8N]

theorem S8_dvd (n : ℕ) : S8N n % 96 = 0 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 96 ∧ n = 96 * q + r :=
    ⟨n / 96, n % 96, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 96).symm⟩
  have h1 : S8N (96 * q + r) = S8N r + 96 * ((88 * q + 4 * (96 * q ^ 2 + 2 * q * r)
      + 8 * (96 ^ 2 * q ^ 3 + 3 * 96 * q ^ 2 * r + 3 * q * r ^ 2)
      + 2 * (96 ^ 3 * q ^ 4 + 4 * 96 ^ 2 * q ^ 3 * r + 6 * 96 * q ^ 2 * r ^ 2 + 4 * q * r ^ 3)) : ℤ) := by
    simp only [S8N]
    rw [pow_add, pow_mul]
    push_cast
    norm_num
    ring
  rw [h1, Int.add_mul_emod_self_left, S8_small r hr]

theorem S8_a (n : ℕ) : 96 * a n = S8N n := by
  have := S8_dvd n
  unfold a
  rw [show (93 + 3 * (-1) ^ n + 88 * (n : ℤ) + 4 * (n : ℤ) ^ 2 + 8 * (n : ℤ) ^ 3 + 2 * (n : ℤ) ^ 4)
    = S8N n from rfl]
  omega

theorem S8_rec (m : ℕ) :
    a (m + 6) - 4 * a (m + 5) + 5 * a (m + 4) - 5 * a (m + 2) + 4 * a (m + 1) - a m = 0 := by
  have h : 96 * (a (m + 6) - 4 * a (m + 5) + 5 * a (m + 4) - 5 * a (m + 2) + 4 * a (m + 1) - a m)
      = 0 := by
    have e : 96 * (a (m + 6) - 4 * a (m + 5) + 5 * a (m + 4) - 5 * a (m + 2) + 4 * a (m + 1) - a m)
        = S8N (m + 6) - 4 * S8N (m + 5) + 5 * S8N (m + 4) - 5 * S8N (m + 2) + 4 * S8N (m + 1)
          - S8N m := by
      rw [← S8_a, ← S8_a, ← S8_a, ← S8_a, ← S8_a, ← S8_a]; ring
    rw [e]
    simp only [S8N, pow_succ]
    push_cast
    ring
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a271480.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
      show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega,
      show m + 6 - 6 = m by omega]
    linarith [S8_rec m]
  · have hL : (PowerSeries.mk a * ((1 - X) ^ 5 * (1 + X)) : PowerSeries ℤ) =
        PowerSeries.mk a - C (4 : ℤ) * (PowerSeries.mk a * X ^ 1)
          + C (5 : ℤ) * (PowerSeries.mk a * X ^ 2) - C (5 : ℤ) * (PowerSeries.mk a * X ^ 4)
          + C (4 : ℤ) * (PowerSeries.mk a * X ^ 5) - PowerSeries.mk a * X ^ 6 := by
      (try simp only [map_ofNat, pow_one]) <;> ring
    have hR : (1 - 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 : PowerSeries ℤ) =
        1 - C (2 : ℤ) * X ^ 1 + X ^ 2 + C (2 : ℤ) * X ^ 3 - X ^ 4 := by
      (try simp only [map_ofNat, pow_one]) <;> ring
    rw [hL, hR]
    ext n
    simp only [map_sub, map_add, coeff_mul_X_pow', coeff_C_mul, coeff_mk,
      coeff_X_pow, coeff_one, coeff_C]
    rcases n with _ | _ | _ | _ | _ | _ | n
    · norm_num [a]
    · norm_num [a]
    · norm_num [a]
    · norm_num [a]
    · norm_num [a]
    · norm_num [a]
    · have := S8_rec n
      simp only [show n + 1 + 1 + 1 + 1 + 1 + 1 = n + 6 by omega,
        show n + 6 - 1 = n + 5 by omega, show n + 6 - 2 = n + 4 by omega,
        show n + 6 - 4 = n + 2 by omega, show n + 6 - 5 = n + 1 by omega,
        show n + 6 - 6 = n by omega]
      generalize a (n + 6) = x6 at this ⊢
      generalize a (n + 5) = x5 at this ⊢
      generalize a (n + 4) = x4 at this ⊢
      generalize a (n + 2) = x2 at this ⊢
      generalize a (n + 1) = x1 at this ⊢
      generalize a n = x0 at this ⊢
      simp only [if_pos (show 1 ≤ n + 6 by omega), if_pos (show 2 ≤ n + 6 by omega),
        if_pos (show 4 ≤ n + 6 by omega), if_pos (show 5 ≤ n + 6 by omega),
        if_pos (show 6 ≤ n + 6 by omega), if_pos (show 3 ≤ n + 6 by omega),
        if_neg (show ¬ (n + 6 = 0) by omega), if_neg (show ¬ (n + 5 = 0) by omega),
        if_neg (show ¬ (n + 6 = 2) by omega), if_neg (show ¬ (n + 6 - 3 = 0) by omega),
        if_neg (show ¬ (n + 6 = 4) by omega)]
      linarith
