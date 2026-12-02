import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1

namespace ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1_H1
open EuclideanGeometry 
open scoped BigOperators Classical

private lemma od_divdiff (p n j : ℕ) (hp : 0 < p) :
    (2 * n) / p ^ j - 2 * (n / p ^ j) = if p ^ j ≤ 2 * (n % p ^ j) then 1 else 0 := by
  have hP : 0 < p ^ j := pow_pos hp j
  have hr := Nat.mod_lt n hP
  have h2n : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have hn := (Nat.mod_add_div n (p ^ j)).symm
    conv_lhs => rw [hn]
    ring
  rw [h2n, Nat.add_mul_div_left _ _ hP]
  clear h2n
  generalize n % p ^ j = r at *
  generalize n / p ^ j = q at *
  generalize p ^ j = P at *
  split_ifs with h
  · rw [Nat.div_eq_of_lt_le (by omega : 1 * P ≤ 2 * r) (by omega : 2 * r < (1 + 1) * P)]; omega
  · rw [Nat.div_eq_of_lt (by omega : 2 * r < P)]; omega

end ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1_H1

open ODStep_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1_H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R2_H4_R1.H1
  intro p n j hp
  exact od_divdiff p n j hp

