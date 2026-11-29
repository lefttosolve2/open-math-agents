import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2
import Mathlib

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2.H1 := by
  intro n p hp
  have hlt : Nat.log p (n + n) < 2 * n + 1 := by
    have hle := Nat.log_le_self p (n + n)
    omega
  have hchoose := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := 2 * n + 1) hp hlt
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, hchoose]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico, two_mul]
