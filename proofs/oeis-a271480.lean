import OMAStatements.S_oeis_a271480

namespace OMA.X_oeis_a271480
open OMA.S_oeis_a271480 PowerSeries

def N (n : ℕ) : ℤ :=
  93 + 3 * (-1) ^ n + 88 * (n : ℤ) + 4 * (n : ℤ) ^ 2 + 8 * (n : ℤ) ^ 3 + 2 * (n : ℤ) ^ 4

theorem small : ∀ r < 96, (96 : ℤ) ∣ N r := by decide

theorem dvdN (n : ℕ) : (96 : ℤ) ∣ N n := by
  have hn : n = n % 96 + 96 * (n / 96) := (Nat.mod_add_div n 96).symm
  set r := n % 96
  set q := n / 96
  have hr : r < 96 := Nat.mod_lt _ (by norm_num)
  rw [hn]
  have key : N (r + 96 * q) = N r + 96 * (88 * (q : ℤ) + 4 * (2 * q * r + 96 * q ^ 2)
      + 8 * (3 * r ^ 2 * q + 3 * r * 96 * q ^ 2 + 96 ^ 2 * q ^ 3)
      + 2 * (4 * r ^ 3 * q + 6 * r ^ 2 * 96 * q ^ 2 + 4 * r * 96 ^ 2 * q ^ 3 + 96 ^ 3 * q ^ 4)) := by
    unfold N
    rw [pow_add, pow_mul]
    push_cast
    ring
  rw [key]
  exact dvd_add (small r hr) (dvd_mul_right _ _)

theorem aN (n : ℕ) : a n * 96 = N n := by
  unfold a
  exact Int.ediv_mul_cancel (dvdN n)

theorem recur (m : ℕ) : a (m + 6) =
    4 * a (m + 5) - 5 * a (m + 4) + 5 * a (m + 2) - 4 * a (m + 1) + a m := by
  have h6 := aN (m + 6)
  have h5 := aN (m + 5)
  have h4 := aN (m + 4)
  have h2 := aN (m + 2)
  have h1 := aN (m + 1)
  have h0 := aN m
  have key : (a (m + 6) - (4 * a (m + 5) - 5 * a (m + 4) + 5 * a (m + 2) - 4 * a (m + 1)
      + a m)) * 96 = 0 := by
    have e : N (m + 6) - 4 * N (m + 5) + 5 * N (m + 4) - 5 * N (m + 2) + 4 * N (m + 1) - N m
        = 0 := by
      unfold N; push_cast; ring
    linear_combination h6 - 4 * h5 + 5 * h4 - 5 * h2 + 4 * h1 - h0 + e
  have := mul_eq_zero.mp key
  rcases this with h | h
  · linarith
  · norm_num at h

end OMA.X_oeis_a271480

open OMA.S_oeis_a271480 OMA.X_oeis_a271480 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a271480.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
      show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega,
      show m + 6 - 6 = m by omega]
    exact recur m
  · have hQ : mk a * (((1 : PowerSeries ℤ) - X) ^ 5 * (1 + X)) =
        mk a - (4 : ℤ) • (mk a * X ^ 1) + (5 : ℤ) • (mk a * X ^ 2)
        - (5 : ℤ) • (mk a * X ^ 4) + (4 : ℤ) • (mk a * X ^ 5) - mk a * X ^ 6 := by
      simp only [zsmul_eq_mul]; push_cast; ring
    have hR : (1 - 2 * X + X ^ 2 + 2 * X ^ 3 - X ^ 4 : PowerSeries ℤ) =
        1 - (2 : ℤ) • X ^ 1 + X ^ 2 + (2 : ℤ) • X ^ 3 - X ^ 4 := by
      simp only [zsmul_eq_mul]; push_cast; ring
    rw [hQ, hR]
    ext n
    simp only [map_sub, map_add, map_zsmul, coeff_mul_X_pow', coeff_mk, smul_eq_mul,
      coeff_X_pow, coeff_one]
    rcases lt_or_ge n 6 with hn | hn
    · interval_cases n <;> simp [a]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      simp only [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
        show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega,
        show m + 6 - 6 = m by omega, show 1 ≤ m + 6 by omega, show 2 ≤ m + 6 by omega,
        show 4 ≤ m + 6 by omega, show 5 ≤ m + 6 by omega, le_add_iff_nonneg_left,
        zero_le, if_true]
      rw [recur m]
      simp
      ring
