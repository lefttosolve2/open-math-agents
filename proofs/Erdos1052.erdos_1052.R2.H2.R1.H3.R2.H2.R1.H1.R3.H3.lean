import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R1.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H2.R1.H1.R3
-- Credit: @brunopjacob

/-! Every odd prime factor `p` of `n` contributes an even factor `1 + p ^ e` to the product, so
`2 ^ k` divides the product `2 * n`, where `k` is the number of odd prime factors. Comparing
exponents of 2 gives `k ≤ 1 + (exponent of 2 in n)`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R1_H1_R3.H3 := by
  intro n hn hprod
  have h1 : ∏ _p ∈ n.primeFactors.erase 2, 2 ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hodd : p % 2 = 1 := by
      rcases hpp.eq_two_or_odd with h | h
      · exact absurd h hp2
      · exact h
    have hx : p ^ n.factorization p % 2 = 1 := by rw [Nat.pow_mod, hodd, one_pow] <;> norm_num
    generalize p ^ n.factorization p = x at hx ⊢
    omega
  rw [Finset.prod_const] at h1
  have h2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have h3 : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := h1.trans h2
  have h4 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : 2 * n ≠ 0)).mp h3
  rw [Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at h4
  omega
