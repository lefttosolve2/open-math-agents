import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R2

namespace Erdos396R2H1

theorem d_le1 : ∀ n p j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1 := by
  intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have h1 : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have h := Nat.mod_add_div n (p ^ j)
    nlinarith
  have h2 : (2 * n) / p ^ j = (2 * (n % p ^ j)) / p ^ j + 2 * (n / p ^ j) := by
    rw [h1, Nat.add_mul_div_left _ _ hq]
  have h3 : n % p ^ j < p ^ j := Nat.mod_lt _ hq
  have h4 : (2 * (n % p ^ j)) / p ^ j < 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    omega
  omega

end Erdos396R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R3_H2_R2.H1 :=
  Erdos396R2H1.d_le1
