import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2_H2_R1

-- An element whose e-th power has order two modulo an odd prime square
-- has e-th power equal to minus one.
def H1 : Prop :=
  ∀ p q e : ℕ, p.Prime → p ≠ 2 →
    orderOf (q : ZMod (p ^ 2)) ∣ 2 * e →
    ¬ orderOf (q : ZMod (p ^ 2)) ∣ e → p ^ 2 ∣ 1 + q ^ e

-- A primitive divisor of x^(2*p) - 1 for x = q^(e/p) has order 2*p.
-- The exceptional pair x = 2, p = 3 is covered by the cutoff.
def H2 : Prop :=
  ∀ p q e : ℕ, p.Prime → 3 < p → 1 < q → 0 < e → p ∣ e →
    ∃ r : ℕ, r.Prime ∧ r ∣ 1 + q ^ e ∧ 2 * p ∣ r - 1

-- Bound repeated primes having an outgoing divisibility relation to
-- another prime of the same unitary perfect number.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p r : ℕ, p.Prime → r.Prime → p ^ 2 ∣ 2 * n →
      r ∣ 2 * n → 2 * p ∣ r - 1 → p ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2.H2 := by
  rintro hminus hprim ⟨A, hbound⟩
  refine ⟨max 3 A, ?_⟩
  intro n hn hc p hp ho q hq _ hd hnd he
  by_cases hsmall : p ≤ 3
  · exact hsmall.trans (le_max_left _ _)
  have hqprime := Nat.prime_of_mem_primeFactors hq
  obtain ⟨hnpos, hprod⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hprod
  have hshift : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hq
  have hpos := hqprime.factorization_pos_of_dvd hnpos.ne' (Nat.dvd_of_mem_primeFactors hq)
  obtain ⟨r, hr, hrs, hres⟩ :=
    hprim p q _ hp (by omega) hqprime.one_lt hpos he
  exact (hbound n hn hc p r hp hr ((hminus p q _ hp ho hd hnd).trans hshift)
    (hrs.trans hshift) hres).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2_H2_R2_H2_R1
