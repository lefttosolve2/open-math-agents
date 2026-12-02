import OMAStatements.S_oeis_a072251

-- Problem: OEIS A072251 title relation for the closed form
-- Upstream: statements/oeis-a072251.lean (declaration OMA.S_oeis_a072251.main)
-- 2^(2n+1) (23 - 6n) = (46 - 12n) 4^n, and (46 - 12n) 4^n - 1 is divisible by 3,
-- so 3 a(n) + 1 equals it exactly.

theorem OMA.solution : type_of% @OMA.S_oeis_a072251.main := by
  intro n
  have h1 : (3 : ℤ) ∣ 4 ^ n - 1 := by
    simpa using sub_dvd_pow_sub_pow (4 : ℤ) 1 n
  have hd : (3 : ℤ) ∣ (46 - (12 : ℤ) * n) * (4 : ℤ) ^ n - 1 := by
    have e : (46 - (12 : ℤ) * n) * (4 : ℤ) ^ n - 1 =
        3 * ((15 - 4 * (n : ℤ)) * 4 ^ n) + (4 ^ n - 1) := by ring
    rw [e]
    exact dvd_add (dvd_mul_right _ _) h1
  have e2 : (23 - 6 * (n : ℤ)) * 2 ^ (2 * n + 1) = (46 - 12 * (n : ℤ)) * 4 ^ n := by
    rw [pow_succ, pow_mul]; ring
  unfold OMA.S_oeis_a072251.a
  rw [e2, Int.mul_ediv_cancel' hd]
  ring
