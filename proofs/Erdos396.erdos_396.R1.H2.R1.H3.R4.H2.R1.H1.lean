import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R1.H3.R4.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R1.H3.R4.H2.R1
-- Credit: @brunopjacob

/-! Kummer's theorem in the form of Mathlib's `Nat.factorization_choose`: the exponent of `p` in
`(2 * n).choose n` is the number of `i ≥ 1` with `p ^ i ≤ 2 * (n % p ^ i)` (a carry at position
`i`). If the digit `d` of `n` at position `r` satisfies `p < 2 * d`, then
`n % p ^ (r + 1) ≥ d * p ^ r`, so `2 * (n % p ^ (r + 1)) ≥ p ^ (r + 1)`: there is a carry at
`i = r + 1`. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R1.H1 := by
  rintro n p hp hp2 ⟨r, hr⟩
  have hmod : n % p ^ (r + 1) = n % p ^ r + p ^ r * ((n / p ^ r) % p) := Nat.mod_pow_succ
  have hmul : p ^ r * p ≤ p ^ r * (2 * ((n / p ^ r) % p)) := Nat.mul_le_mul_left (p ^ r) hr.le
  have hkey : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
    rw [hmod, pow_succ]
    linarith [Nat.zero_le (n % p ^ r)]
  have h2n : p ^ (r + 1) ≤ 2 * n := hkey.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))
  have hlog : r + 1 ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt h2n
  rw [Nat.centralBinom_eq_two_mul_choose,
    Nat.factorization_choose hp (by omega : n ≤ 2 * n) (Nat.lt_succ_self (Nat.log p (2 * n)))]
  apply Finset.card_pos.mpr
  refine ⟨r + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩⟩
  have hsub : 2 * n - n = n := by omega
  rw [hsub]
  linarith
