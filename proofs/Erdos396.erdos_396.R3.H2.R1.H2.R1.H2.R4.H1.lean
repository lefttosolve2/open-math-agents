import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R4
-- Credit: @jaredwilder
-- H1 := ∀ n p : ℕ, p.Prime →     ((Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card =       ∑ j ∈ Ico 1 (2 * n + 1), ((2 * n) / p ^ j - 2 * (n / p ^ j))

open Finset

private theorem digit24 (n a : ℕ) (ha : 0 < a) :
    (2*n)/a - 2*(n/a) = if a ≤ 2*(n%a) then 1 else 0 := by
  have hrem : n%a < a := Nat.mod_lt n ha
  have hdecomp : 2*n = 2*(n%a)+a*(2*(n/a)) := by
    nlinarith [Nat.mod_add_div n a]
  have hdiv : (2*n)/a - 2*(n/a) = (2*(n%a))/a := by
    rw [hdecomp, Nat.add_mul_div_left _ _ ha]
    simp only [Nat.add_sub_cancel_right]
  rw [hdiv]
  split_ifs with h
  · have h1 : 1 ≤ (2*(n%a))/a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
    have h2 : (2*(n%a))/a < 2 := (Nat.div_lt_iff_lt_mul ha).mpr (by omega)
    omega
  · have hlt : 2*(n%a) < a := by omega
    exact Nat.div_eq_of_lt hlt
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp
  classical
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simpa using (digit24 n (p^j) (pow_pos hp.pos _)).symm
