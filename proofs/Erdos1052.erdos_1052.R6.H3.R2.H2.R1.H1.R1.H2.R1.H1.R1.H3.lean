import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1

/-!
Proof of `OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1.H3`:
for any unitary perfect number `n` and any odd prime factor `p` of `n`,
`n.factorization p = ∑ q ∈ n.primeFactors, (q ^ n.factorization q + 1).factorization p`.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro n hn p _hp hp2
  have hprod : ∏ q ∈ n.primeFactors, (q ^ n.factorization q + 1) = 2 * n := by
    simpa only [add_comm] using OMA.R_Erdos1052_erdos_1052_R6_H3_R2.prod_eq_two_mul hn
  have hfac := congrArg (fun m => m.factorization p) hprod
  rw [Nat.factorization_prod (fun q _ => Nat.succ_ne_zero _), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by norm_num) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply, if_neg hp2.symm, zero_add] at hfac
  exact hfac.symm
