import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R1.H1`
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1.H1 := by
  intro n k p hp hdvd
  induction k with
  | zero =>
    simp [Nat.descFactorial_one] at hdvd
    exact ⟨0, le_rfl, hdvd⟩
  | succ k ih =>
    rw [Nat.descFactorial_succ] at hdvd
    obtain h | h := hp.dvd_mul.mp hdvd
    · exact ⟨k + 1, le_rfl, h⟩
    · obtain ⟨i, hik, hi⟩ := ih h
      exact ⟨i, Nat.le_succ_of_le hik, hi⟩
