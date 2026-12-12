import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H2_R1

-- Credit: @NathanNT
open Finset OMA.R_Erdos1052_erdos_1052_R4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4_H2_R2_H2_R2_H2_R1.H2 := by
  intro n hn hd m s
  let a := n.factorization 3
  have ha : a ≠ 0 := (Nat.prime_three.factorization_pos_of_dvd hn.2.ne' hd).ne'
  have hm : 0 < m := Nat.ordCompl_pos 3 hn.2.ne'
  have dec : 3 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have cop : Nat.Coprime 3 m := Nat.coprime_ordCompl Nat.prime_three hn.2.ne'
  have bal : (1 + 3 ^ a) * s = 2 * n := by
    have mul := usig_mul_of_coprime (cop.pow_left a)
    rw [usig_prime_pow Nat.prime_three ha, usig_eq_prod hm.ne', dec, usig_of_perfect hn] at mul
    exact mul.symm
  have eq : s + 3 ^ a * s = 3 ^ a * (2 * m) := by
    rw [add_mul, one_mul] at bal
    rw [bal, ← dec]
    ring
  have hs : 0 < s := by
    unfold s
    exact prod_pos fun p _ => by omega
  have lt : s < 2 * m := by
    exact lt_of_mul_lt_mul_left (show 3 ^ a * s < 3 ^ a * (2 * m) by omega)
      (Nat.zero_le _)
  refine ⟨Nat.prime_three.coprime_iff_not_dvd.mp cop, lt, ?_⟩
  change s = 3 ^ a * (2 * m - s)
  rw [Nat.mul_sub_left_distrib, ← eq, Nat.add_sub_cancel]
