import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4

/-!
# Carry indicator identity for doubling in base `p`

For any positive modulus `m = p ^ j`, writing `n = m * (n / m) + n % m` gives
`2 * n = m * (2 * (n / m)) + 2 * (n % m)` with `2 * (n % m) < 2 * m`, so
`(2 * n) / m - 2 * (n / m)` is `1` when `m ≤ 2 * (n % m)` and `0` otherwise.
Summing over `Icc 1 (Nat.log p (2 * n))` gives the filter cardinality.
-/

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R4
-- Credit: @tarnhold

private lemma two_mul_div_sub (n m : ℕ) (hm : 0 < m) :
    (2 * n) / m - 2 * (n / m) = if m ≤ 2 * (n % m) then 1 else 0 := by
  have hdiv := Nat.div_add_mod n m
  have hmod := Nat.mod_lt n hm
  have h2m : m * (2 * (n / m)) = 2 * (m * (n / m)) := by ring
  split_ifs with h
  · have hq : (2 * n) / m = 2 * (n / m) + 1 := by
      have h1 : 2 * n = (2 * (n % m) - m) + m * (2 * (n / m) + 1) := by
        rw [Nat.mul_add, mul_one, h2m]
        omega
      rw [h1, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega)]
      omega
    omega
  · have hq : (2 * n) / m = 2 * (n / m) := by
      have h1 : 2 * n = 2 * (n % m) + m * (2 * (n / m)) := by
        rw [h2m]
        omega
      rw [h1, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (by omega)]
      omega
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4.H1 := by
  intro n p hp
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (two_mul_div_sub n (p ^ j) (pow_pos hp.pos j)).symm
