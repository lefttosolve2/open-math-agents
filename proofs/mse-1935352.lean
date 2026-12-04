import OMAStatements.S_mse_1935352
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1935352.main := by
  intro n
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r : ℕ, r < 4 ∧ n = 4 * q + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  have e : ∀ b : ℕ, b ^ 4 % 5 = 1 → b ^ (4 * q + r) ≡ b ^ r [MOD 5] := by
    intro b hb
    have hb4 : b ^ 4 ≡ 1 [MOD 5] := by simpa [Nat.ModEq] using hb
    have := (hb4.pow q).mul_right (b ^ r)
    rw [one_pow, one_mul, ← pow_mul, ← pow_add] at this
    exact this
  have hsum : (1 ^ (4 * q + r) + 2 ^ (4 * q + r) + 3 ^ (4 * q + r) + 4 ^ (4 * q + r)) ≡ (1 ^ r + 2 ^ r + 3 ^ r + 4 ^ r) [MOD 5] :=
    (((e 1 (by norm_num)).add (e 2 (by norm_num))).add (e 3 (by norm_num))).add (e 4 (by norm_num))
  have hsum2 : (1 ^ (4 * q + r) + 2 ^ (4 * q + r) + 3 ^ (4 * q + r) + 4 ^ (4 * q + r)) % 5 = (1 ^ r + 2 ^ r + 3 ^ r + 4 ^ r) % 5 := hsum
  rw [Nat.dvd_iff_mod_eq_zero, hsum2]
  interval_cases r <;> norm_num <;> omega
