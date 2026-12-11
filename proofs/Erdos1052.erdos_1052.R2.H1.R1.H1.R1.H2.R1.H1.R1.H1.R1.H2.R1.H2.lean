import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R2 (mem_udiv self_mem_udiv proper_eq_erase sum_udiv_eq_sum_proper_add sum_udiv_of_isUnitaryPerfect factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv sum_udiv_eq_prod)
-- Reused by lts-wiki: OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 states the same proposition as OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2_H1_R1_H1_R1.H2,
-- solved in proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H2.lean (LTS c3af89f). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3af89f11f062f6a645ce4b08a52d443f2152a0e/proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2.H1.R1.H1.R1.H2.lean (via LTS Wiki)


-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1.R1.H2: for an odd prime power q^e exactly dividing a unitary perfect n, the product formula
-- (q^e + 1) * prod_{p != q} (p^e_p + 1) = 2 n = 2 q^e (n / q^e) and gcd(q^e, q^e + 1) = 1 give both divisibilities.

namespace OMA.P_Erdos1052_upf_split

-- The lemmas below (through pf) are copied from the merged proof file
-- proofs/Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R2.H3.R2.H1.lean (which copies them from the merged root reduction Erdos1052.erdos_1052.R2).

-- Membership in the set of all unitary divisors of n (n itself included).

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.

-- The product formula for the unitary divisor sum, with the factors written p ^ e + 1.
theorem pf : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n := by
  intro n hn
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hsum
  rw [← hsum]
  exact Finset.prod_congr rfl (fun p _ => add_comm _ _)

theorem split : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ q ∈ n.primeFactors.erase 2, q ^ n.factorization q ∣
        ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) ∧
      1 + q ^ n.factorization q ∣ 2 * (n / q ^ n.factorization q)) := by
  intro n hn q hq
  have hqP : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← pf n hn]
    exact Finset.prod_congr rfl (fun p _ => add_comm _ _)
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) hqP
  rw [hprod] at hsplit
  set R := ∏ p ∈ n.primeFactors.erase q, (1 + p ^ n.factorization p) with hR
  set Q := q ^ n.factorization q with hQ
  have hQdvd : Q ∣ n := Nat.ordProj_dvd n q
  obtain ⟨m, hm⟩ := hQdvd
  have hQpos : 0 < Q := by
    have : 0 < q := Nat.pos_of_mem_primeFactors hqP
    positivity
  have hmdiv : n / Q = m := by
    rw [hm]
    exact Nat.mul_div_cancel_left m hQpos
  have hcop : Nat.Coprime Q (1 + Q) := by
    rw [add_comm]
    exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right _)
  have hsplit' : (1 + Q) * R = Q * (2 * m) := by
    rw [hsplit, hm]; ring
  refine ⟨?_, ?_⟩
  · have h1 : Q ∣ (1 + Q) * R := ⟨2 * m, hsplit'⟩
    exact hcop.dvd_of_dvd_mul_left h1
  · rw [hmdiv]
    have h2 : (1 + Q) ∣ Q * (2 * m) := ⟨R, hsplit'.symm⟩
    exact hcop.symm.dvd_of_dvd_mul_left h2

end OMA.P_Erdos1052_upf_split

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.P_Erdos1052_upf_split.split
