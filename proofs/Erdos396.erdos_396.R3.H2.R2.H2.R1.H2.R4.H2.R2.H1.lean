import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R2

open Finset

private theorem carry_of_high_digit {n p r : ℕ} (hp : 0 < p)
    (hdigit : p ≤ 2 * ((n / p ^ r) % p)) :
    1 ≤ (2 * n) / p ^ (r + 1) - 2 * (n / p ^ (r + 1)) := by
  let q := n / p ^ r
  have hdouble : 2 * q ≤ (2 * n) / p ^ r := by
    apply (Nat.le_div_iff_mul_le (pow_pos hp r)).2
    simpa [q, mul_assoc] using Nat.mul_le_mul_left 2 (Nat.div_mul_le_self n (p ^ r))
  have hdigit' : p ≤ 2 * (q % p) := hdigit
  have hcarry : 2 * (q / p) + 1 ≤ ((2 * n) / p ^ r) / p := by
    apply (Nat.le_div_iff_mul_le hp).2
    calc
      (2 * (q / p) + 1) * p = 2 * (p * (q / p)) + p := by ring
      _ ≤ 2 * (p * (q / p) + q % p) := by omega
      _ = 2 * q := by rw [Nat.div_add_mod]
      _ ≤ (2 * n) / p ^ r := hdouble
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  change 1 ≤ ((2 * n) / p ^ r) / p - 2 * (q / p)
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R4_H2_R2.H1 := by
  intro n p hp
  let L := Nat.log p (2 * n)
  let high := (range L).filter (fun r => p ≤ 2 * ((n / p ^ r) % p))
  let carry (j : ℕ) := (2 * n) / p ^ j - 2 * (n / p ^ j)
  have hinterval : Icc 1 L = Ico 1 (L + 1) := by
    ext j
    simp only [mem_Icc, mem_Ico]
    omega
  have hbound : high.card ≤ ∑ j ∈ Icc 1 L, carry j := calc
    high.card = ∑ r ∈ high, (1 : ℕ) := by simp
    _ ≤ ∑ r ∈ high, carry (r + 1) :=
      sum_le_sum fun r hr => carry_of_high_digit hp.pos (mem_filter.mp hr).2
    _ ≤ ∑ r ∈ range L, carry (r + 1) := sum_le_sum_of_subset (filter_subset _ _)
    _ = ∑ j ∈ Icc 1 L, carry j := by
      rw [hinterval, sum_Ico_eq_sum_range]
      simp [add_comm]
  simpa only [high, L, carry] using hbound
