import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R1.H2.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R1.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1_H3

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1.H3
  intro n hpos hprod
  have hn0 : n ≠ 0 := hpos.ne'
  have h1 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ∣ 2 * n := by
    rw [← hprod]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  have h2 : 2 ^ (n.primeFactors.erase 2).card ∣
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two hp2).pow
    rcases hodd with ⟨k, hk⟩
    exact ⟨k + 1, by omega⟩
  have h3 := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp (h2.trans h1)
  rw [Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at h3
  omega

end ODStep_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1.H3 := ODStep_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R1_H3.leaf
