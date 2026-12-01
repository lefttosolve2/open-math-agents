import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1
import Mathlib

/-!
# Step `H1` of the reduction `Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H2.R3.H2.R1.H1`

Writing `n = p ^ j * (n / p ^ j) + n % p ^ j` and doubling, the quotient rule
`Nat.add_mul_div_left` gives `(2 * n) / p ^ j = (2 * (n % p ^ j)) / p ^ j +
2 * (n / p ^ j)`, so the difference `(2 * n) / p ^ j - 2 * (n / p ^ j)` is
exactly `(2 * (n % p ^ j)) / p ^ j`. Since `n % p ^ j < p ^ j`, this quotient is
`< 2`, hence `1` precisely when `p ^ j ≤ 2 * (n % p ^ j)` (a carry) and `0`
otherwise (`Nat.div_eq_of_lt`).
-/

-- Credit: @TnzGit

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1.H1 := by
  intro p n j hp
  have hpj : 0 < p ^ j := Nat.pow_pos hp
  have hmod : n % p ^ j < p ^ j := Nat.mod_lt n hpj
  have hdiv : p ^ j * (n / p ^ j) + n % p ^ j = n := Nat.div_add_mod n (p ^ j)
  have htwo : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have h1 : 2 * n = 2 * (n % p ^ j + p ^ j * (n / p ^ j)) :=
      (congrArg (2 * ·) (Nat.mod_add_div n (p ^ j))).symm
    rw [h1, Nat.mul_add]
    rw [show 2 * (p ^ j * (n / p ^ j)) = p ^ j * (2 * (n / p ^ j)) by
      exact Nat.mul_left_comm 2 (p ^ j) _]
  have hq : (2 * n) / p ^ j = (2 * (n % p ^ j)) / p ^ j + 2 * (n / p ^ j) := by
    rw [htwo, Nat.add_mul_div_left (2 * (n % p ^ j)) (2 * (n / p ^ j)) hpj]
  have hlt : (2 * (n % p ^ j)) / p ^ j < 2 := Nat.div_lt_of_lt_mul (by omega)
  rw [hq, Nat.add_sub_cancel]
  by_cases h : p ^ j ≤ 2 * (n % p ^ j)
  · rw [if_pos h]
    have h1 : 1 ≤ (2 * (n % p ^ j)) / p ^ j := (Nat.one_le_div_iff hpj).2 h
    omega
  · rw [if_neg h]
    exact Nat.div_eq_of_lt (by omega)
