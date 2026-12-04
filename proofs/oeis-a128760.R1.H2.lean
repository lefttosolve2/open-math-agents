import OMAReductions.R_oeis_a128760_R1

namespace OMA.K1_oeis_a128760_H2

theorem pmod {a m d : ℕ} (h : a ^ d % m = 1) (n : ℕ) : a ^ n % m = a ^ (n % d) % m := by
  have hm : 1 % m = 1 := by
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m <;> omega
    · exact Nat.mod_eq_of_lt hm
  conv_lhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (a ^ d), h,
    one_pow, hm, one_mul, Nat.mod_mod]

end OMA.K1_oeis_a128760_H2

open OMA.K1_oeis_a128760_H2 in
theorem OMA.solution : OMA.R_oeis_a128760_R1.H2 := by
  refine ⟨36, fun k j l _ hj hl heq => ?_⟩
  rcases (show j = 0 ∨ j = 2 ∨ 3 ≤ j by omega) with rfl | rfl | hj3
  · -- j = 0
    exfalso
    have h3l : 3 ∣ 3 ^ l := dvd_pow_self 3 (by omega)
    have e3 : (4 + 2 ^ k) % 3 = (3 ^ 0 + 3 ^ l) % 3 := by rw [heq]
    rw [Nat.add_mod, pmod (show 2 ^ 2 % 3 = 1 by norm_num) k, Nat.add_mod (3 ^ 0),
      Nat.mod_eq_zero_of_dvd h3l] at e3
    have t3 : ∀ r : Fin 2, (4 % 3 + 2 ^ (r : ℕ) % 3) % 3 ≠ (3 ^ 0 % 3 + 0) % 3 := by decide
    exact t3 ⟨k % 2, Nat.mod_lt _ (by norm_num)⟩ e3
  · -- j = 2
    rcases (show l = 1 ∨ l = 3 ∨ 5 ≤ l by omega) with rfl | rfl | hl5
    · norm_num
    · norm_num
    exfalso
    have h27l : 3 ^ 3 ∣ 3 ^ l := Nat.pow_dvd_pow 3 (by omega)
    have e27 : (4 + 2 ^ k) % 3 ^ 3 = (3 ^ 2 + 3 ^ l) % 3 ^ 3 := by rw [heq]
    rw [Nat.add_mod, pmod (show 2 ^ 18 % 3 ^ 3 = 1 by norm_num) k, Nat.add_mod (3 ^ 2),
      Nat.mod_eq_zero_of_dvd h27l] at e27
    have t27 : ∀ r : Fin 18, (4 % 3 ^ 3 + 2 ^ (r : ℕ) % 3 ^ 3) % 3 ^ 3 =
        (3 ^ 2 % 3 ^ 3 + 0) % 3 ^ 3 → (r : ℕ) = 5 := by decide
    have hk : k % 18 = 5 := t27 ⟨k % 18, Nat.mod_lt _ (by norm_num)⟩ e27
    have hk6 : 6 ≤ k := by
      by_contra hk6
      have h1 : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : 3 ^ 5 ≤ 3 ^ l := Nat.pow_le_pow_right (by norm_num) hl5
      have h3 : (2 : ℕ) ^ 5 = 32 := by norm_num
      have h4 : (3 : ℕ) ^ 5 = 243 := by norm_num
      have h5 : (3 : ℕ) ^ 2 = 9 := by norm_num
      omega
    have e64 : (4 + 2 ^ k) % 2 ^ 6 = (3 ^ 2 + 3 ^ l) % 2 ^ 6 := by rw [heq]
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hk6), Nat.add_mod (3 ^ 2),
      pmod (show 3 ^ 16 % 2 ^ 6 = 1 by norm_num) l] at e64
    have t64 : ∀ r : Fin 16, (4 % 2 ^ 6 + 0) % 2 ^ 6 =
        (3 ^ 2 % 2 ^ 6 + 3 ^ (r : ℕ) % 2 ^ 6) % 2 ^ 6 → (r : ℕ) = 11 := by decide
    have hl16 : l % 16 = 11 := t64 ⟨l % 16, Nat.mod_lt _ (by norm_num)⟩ e64
    have e17 : (4 + 2 ^ k) % 17 = (3 ^ 2 + 3 ^ l) % 17 := by rw [heq]
    rw [Nat.add_mod, pmod (show 2 ^ 8 % 17 = 1 by norm_num) k, Nat.add_mod (3 ^ 2),
      pmod (show 3 ^ 16 % 17 = 1 by norm_num) l, hl16] at e17
    have t17 : ∀ a : Fin 8, (a : ℕ) % 2 = 1 → (4 % 17 + 2 ^ (a : ℕ) % 17) % 17 ≠
        (3 ^ 2 % 17 + 3 ^ 11 % 17) % 17 := by decide
    exact t17 ⟨k % 8, Nat.mod_lt _ (by norm_num)⟩ (by show k % 8 % 2 = 1; omega) e17
  · -- j ≥ 3
    exfalso
    have h27j : 3 ^ 3 ∣ 3 ^ j := Nat.pow_dvd_pow 3 hj3
    rcases (show l = 1 ∨ 3 ≤ l by omega) with rfl | hl3
    · have e27 : (4 + 2 ^ k) % 3 ^ 3 = (3 ^ j + 3 ^ 1) % 3 ^ 3 := by rw [heq]
      rw [Nat.add_mod, pmod (show 2 ^ 18 % 3 ^ 3 = 1 by norm_num) k, Nat.add_mod (3 ^ j),
        Nat.mod_eq_zero_of_dvd h27j] at e27
      have t27 : ∀ r : Fin 18, (4 % 3 ^ 3 + 2 ^ (r : ℕ) % 3 ^ 3) % 3 ^ 3 =
          (0 + 3 ^ 1 % 3 ^ 3) % 3 ^ 3 → (r : ℕ) = 9 := by decide
      have hk : k % 18 = 9 := t27 ⟨k % 18, Nat.mod_lt _ (by norm_num)⟩ e27
      have e19 : (4 + 2 ^ k) % 19 = (3 ^ j + 3 ^ 1) % 19 := by rw [heq]
      rw [Nat.add_mod, pmod (show 2 ^ 18 % 19 = 1 by norm_num) k, hk, Nat.add_mod (3 ^ j),
        pmod (show 3 ^ 18 % 19 = 1 by norm_num) j] at e19
      have t19 : ∀ b : Fin 18, (4 % 19 + 2 ^ 9 % 19) % 19 ≠
          (3 ^ (b : ℕ) % 19 + 3 ^ 1 % 19) % 19 := by decide
      exact t19 ⟨j % 18, Nat.mod_lt _ (by norm_num)⟩ e19
    · have h27l : 3 ^ 3 ∣ 3 ^ l := Nat.pow_dvd_pow 3 hl3
      have e27 : (4 + 2 ^ k) % 3 ^ 3 = (3 ^ j + 3 ^ l) % 3 ^ 3 := by rw [heq]
      rw [Nat.add_mod, pmod (show 2 ^ 18 % 3 ^ 3 = 1 by norm_num) k, Nat.add_mod (3 ^ j),
        Nat.mod_eq_zero_of_dvd h27j, Nat.mod_eq_zero_of_dvd h27l] at e27
      have t27 : ∀ r : Fin 18, (4 % 3 ^ 3 + 2 ^ (r : ℕ) % 3 ^ 3) % 3 ^ 3 =
          (0 + 0) % 3 ^ 3 → (r : ℕ) = 11 := by decide
      have hk : k % 18 = 11 := t27 ⟨k % 18, Nat.mod_lt _ (by norm_num)⟩ e27
      have hk9 : k % 9 = 2 := by omega
      have e73 : (4 + 2 ^ k) % 73 = (3 ^ j + 3 ^ l) % 73 := by rw [heq]
      rw [Nat.add_mod, pmod (show 2 ^ 9 % 73 = 1 by norm_num) k, hk9, Nat.add_mod (3 ^ j),
        pmod (show 3 ^ 12 % 73 = 1 by norm_num) j, pmod (show 3 ^ 12 % 73 = 1 by norm_num) l] at e73
      have t73 : ∀ a b : Fin 12, (a : ℕ) % 2 = 0 → (b : ℕ) % 2 = 1 →
          (4 % 73 + 2 ^ 2 % 73) % 73 ≠ (3 ^ (a : ℕ) % 73 + 3 ^ (b : ℕ) % 73) % 73 := by decide
      exact t73 ⟨j % 12, Nat.mod_lt _ (by norm_num)⟩ ⟨l % 12, Nat.mod_lt _ (by norm_num)⟩
        (by show j % 12 % 2 = 0; omega) (by show l % 12 % 2 = 1; omega) e73
