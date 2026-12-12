import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R1

/-!
# Proof of Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R2.H3.R1.H2

If `p ∣ n - i` and `p ∣ n + 1` (`i ≤ k < k + 1 ≤ n`), then `p ∣ (n + 1) - (n - i) = i + 1`,
contradicting `i + 1 ≤ k + 1 < p`. Hence `(n - i).factorization p = 0`.
-/

namespace OMA.Proof_Erdos396_Up75394_H2

theorem solution_aux :
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R1.H2 := by
  intro p k n i _hp hkn hkp hik hdvd
  refine Nat.factorization_eq_zero_of_not_dvd fun hsub => ?_
  have hd : p ∣ (n + 1) - (n - i) := Nat.dvd_sub hdvd hsub
  have heq : (n + 1) - (n - i) = i + 1 := by omega
  rw [heq] at hd
  have hle : p ≤ i + 1 := Nat.le_of_dvd (Nat.succ_pos i) hd
  omega

end OMA.Proof_Erdos396_Up75394_H2

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R1.H2 :=
  OMA.Proof_Erdos396_Up75394_H2.solution_aux
