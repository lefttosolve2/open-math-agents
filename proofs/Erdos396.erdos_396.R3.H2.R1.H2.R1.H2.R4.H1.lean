import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4
import Mathlib

theorem gap (p n j : ℕ) (hp : 0 < p) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
  have hq : 0 < p ^ j := Nat.pow_pos hp
  set q := p ^ j
  have hmod : n % q < q := Nat.mod_lt n hq
  have h2 : 2 * (n % q) < 2 * q := Nat.mul_lt_mul_of_pos_left hmod (by decide : 0 < 2)
  have hsum : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by
    calc
      2 * n = 2 * (q * (n / q) + n % q) := by rw [Nat.div_add_mod n q]
      _ = 2 * (q * (n / q)) + 2 * (n % q) := Nat.mul_add _ _ _
      _ = 2 * q * (n / q) + 2 * (n % q) := by rw [Nat.mul_assoc]
      _ = q * 2 * (n / q) + 2 * (n % q) := by rw [Nat.mul_comm 2 q]
      _ = q * (2 * (n / q)) + 2 * (n % q) := by rw [Nat.mul_assoc]
  have hdiv : (2 * n) / q = 2 * (n / q) + (2 * (n % q)) / q := by
    rw [hsum]
    exact Nat.mul_add_div hq (2 * (n / q)) (2 * (n % q))
  rw [hdiv, Nat.add_sub_cancel_left]
  by_cases hle : q ≤ 2 * (n % q)
  · rw [if_pos hle]
    have hge : 1 ≤ (2 * (n % q)) / q :=
      (Nat.le_div_iff_mul_le hq).mpr (by simpa [Nat.one_mul] using hle)
    have hlt2 : (2 * (n % q)) / q < 2 := (Nat.div_lt_iff_lt_mul hq).mpr h2
    omega
  · rw [if_neg hle]
    rw [Nat.not_le] at hle
    exact Nat.div_eq_of_lt hle

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R4.H1 := by
  intro n p hp
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl ?_
  intro j _hj
  simpa using (gap p n j hp.pos).symm

