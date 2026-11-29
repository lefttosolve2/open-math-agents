import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3.H2 := by
  intro m p hm9 hp hmp
  apply Nat.factorization_eq_zero_of_not_dvd
  have hnd : ∀ k : ℕ, k ≤ m → ¬ p ∣ m.descFactorial k := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.descFactorial_zero]; exact hp.not_dvd_one
    | succ k ih =>
      intro hk hdvd
      rw [Nat.descFactorial_succ] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · have hpos : 0 < m - k := by omega
        have hle := Nat.le_of_dvd hpos h1
        omega
      · exact ih (by omega) h2
  exact hnd 9 hm9
