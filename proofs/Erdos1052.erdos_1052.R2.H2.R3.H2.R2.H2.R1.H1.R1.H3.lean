import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R1
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1_H3

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1.H3
  intro n hn hprod
  have hodd : ∀ p ∈ n.primeFactors.erase 2, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp2 := Finset.ne_of_mem_erase hp
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have ho : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    rcases ho with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  have hc : 2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd _ _ hodd).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _))
  have hv : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul two_ne_zero hn.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]; ring
  have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hc
  omega

end ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1.H3 := ODStep_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R1_H3.leaf
