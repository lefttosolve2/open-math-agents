import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R1.H2.R1.H3.R1.H1.R1.H1`

Direct application of Kummer's theorem (`Nat.factorization_choose'`).
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro m p hp hcarry
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (m + m)))]
  simpa only [← two_mul] using hcarry
