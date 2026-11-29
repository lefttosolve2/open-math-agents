import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro p n hp
  have key := Nat.factorization_choose' (p := p) (n := n) (k := n) (b := Nat.log p (2 * n) + 1) hp
    (by rw [← two_mul]; omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, key]
  apply le_of_eq
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico, two_mul]
  omega
