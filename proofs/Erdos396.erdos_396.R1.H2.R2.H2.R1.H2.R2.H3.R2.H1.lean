import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R1.H2.R2.H3.R2
-- Credit: @ultimatechris
-- H1 := ∀ n p j : ℕ, 0 < p → (2 * n) / p ^ j - 2 * (n / p ^ j) ≤ 1

namespace OMA.P_Erdos396_div

-- Doubling before dividing differs from dividing then doubling by at most one.
lemma sub_le_one (n d : ℕ) (hd : 0 < d) : (2 * n) / d - 2 * (n / d) ≤ 1 := by
  have h1 : ((2 * n) / d) * d ≤ 2 * n := Nat.div_mul_le_self _ _
  have h2 : n = d * (n / d) + n % d := (Nat.div_add_mod n d).symm
  have h3 : n % d < d := Nat.mod_lt n hd
  have h4 : 2 * n < (2 * (n / d) + 2) * d := by nlinarith
  have h5 : (2 * n) / d < 2 * (n / d) + 2 := by
    have h6 : ((2 * n) / d) * d < (2 * (n / d) + 2) * d := lt_of_le_of_lt h1 h4
    exact (Nat.mul_lt_mul_right hd).mp h6
  omega

end OMA.P_Erdos396_div

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R2_H3_R2.H1 := by
  intro n p j hp
  exact OMA.P_Erdos396_div.sub_le_one n (p ^ j) (pow_pos hp j)

