import OMAReductions.R_oeis_a088783_R1

-- Step oeis-a088783.R1.H1: 10 * 185^k + 1 is composite when k is odd, 5 | k, k = 2 mod 3 or k = 18 mod 20.
-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- Covering primes: 3 (185^2 = 1 mod 3), 11 (185^5 = 1 mod 11), 13 (185^3 = 1 mod 13), 41 (185^20 = 1 mod 41).

/-- If `185^L = 1 (mod p)` and `p ∣ 10 * 185^r + 1`, then `p ∣ 10 * 185^(L*j + r) + 1` for all `j`. -/
lemma cover185 (p L r : ℕ) (hp : 1 < p) (hL : 185 ^ L % p = 1) (hr : (10 * 185 ^ r + 1) % p = 0)
    (j : ℕ) : p ∣ 10 * 185 ^ (L * j + r) + 1 := by
  have h1 : (185 ^ L) ^ j ≡ 1 [MOD p] := by
    have : 185 ^ L ≡ 1 [MOD p] := by
      unfold Nat.ModEq
      rw [hL, Nat.mod_eq_of_lt hp]
    simpa using this.pow j
  have h2 : 10 * 185 ^ (L * j + r) + 1 ≡ 10 * 185 ^ r + 1 [MOD p] := by
    rw [pow_add, pow_mul]
    simpa using ((h1.mul_right (185 ^ r)).mul_left 10).add_right 1
  exact Nat.modEq_zero_iff_dvd.mp (h2.trans hr)

theorem OMA.solution : OMA.R_oeis_a088783_R1.H1 := by
  intro k hk hc hprime
  have big : 41 < 10 * 185 ^ k + 1 := by
    have : 185 ≤ 185 ^ k := by
      calc 185 = 185 ^ 1 := by norm_num
        _ ≤ 185 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega
  have key : ∀ p, 2 ≤ p → p ≤ 41 → p ∣ 10 * 185 ^ k + 1 → False := fun p hp2 hp41 hd =>
    Nat.not_prime_of_dvd_of_lt hd hp2 (by omega) hprime
  rcases hc with h | h | h | h
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
    exact key 3 (by norm_num) (by norm_num) (cover185 3 2 1 (by norm_num) (by norm_num) (by norm_num) j)
  · obtain ⟨j, rfl⟩ : ∃ j, k = 5 * j + 0 := ⟨k / 5, by omega⟩
    exact key 11 (by norm_num) (by norm_num) (cover185 11 5 0 (by norm_num) (by norm_num) (by norm_num) j)
  · obtain ⟨j, rfl⟩ : ∃ j, k = 3 * j + 2 := ⟨k / 3, by omega⟩
    exact key 13 (by norm_num) (by norm_num) (cover185 13 3 2 (by norm_num) (by norm_num) (by norm_num) j)
  · obtain ⟨j, rfl⟩ : ∃ j, k = 20 * j + 18 := ⟨k / 20, by omega⟩
    exact key 41 (by norm_num) (by norm_num) (cover185 41 20 18 (by norm_num) (by norm_num) (by norm_num) j)
