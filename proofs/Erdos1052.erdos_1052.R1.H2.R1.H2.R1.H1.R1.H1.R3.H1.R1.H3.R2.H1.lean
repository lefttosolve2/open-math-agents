import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R2 (kdiv chain)

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R3_H1_R1_H3_R2.H1 := by
  refine ⟨0, ?_⟩
  intro n hn _ S hSdef hSb hprod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp2 _ _ _ c
  exfalso
  have pp2 : Nat.Prime 9113387193240421672340993 := ((hSdef _).1 hp2).1
  have d2 : 9113387193240421672340993 ∣ n :=
    dvd_trans (dvd_pow_self _ two_ne_zero) ((hSdef _).1 hp2).2.2
  have c8 : n.factorization 9113387193240421672340993 % (2 * 8) = 8 := c
  have h449 : 449 ∣ n := kdiv (q := 449) hn pp2 d2 c8 (by norm_num) (by norm_num)
  have h450 : 1 + 449 ∣ 2 * n :=
    chain n 449 hn S hSdef hSb hprod (by norm_num) (by norm_num) (by norm_num) h449
  have h25 : 25 ∣ n :=
    Nat.Coprime.dvd_of_dvd_mul_left (by norm_num : Nat.Coprime 25 2)
      ((by norm_num : 25 ∣ 1 + 449).trans h450)
  have h5sq : 5 ^ 2 ∣ n := by norm_num; exact h25
  have h5S : 5 ∈ S := (hSdef 5).2 ⟨by norm_num, by norm_num, h5sq⟩
  have h128 := (hSb 5 h5S).1
  norm_num at h128
