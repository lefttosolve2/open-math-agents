import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3
import Mathlib

private lemma not_dvd_descFactorial_of_lt {p : ℕ} (hp : p.Prime) :
    ∀ k m : ℕ, k ≤ m → m < p → ¬ p ∣ m.descFactorial k
  | 0, _, _, _ => by simp [hp.not_dvd_one]
  | k + 1, m, hkm, hmp => by
      rw [Nat.descFactorial_succ, hp.dvd_mul]
      rintro (hd1 | hd2)
      · exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd1
      · exact not_dvd_descFactorial_of_lt hp k m (by omega) hmp hd2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3.H2 := by
  intro m p hm hp hmp
  exact Nat.factorization_eq_zero_of_not_dvd (not_dvd_descFactorial_of_lt hp 9 m hm hmp)
