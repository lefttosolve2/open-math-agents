import OMAReductions.R_Erdos396_erdos_396_R10_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R2.H1 := by
  intro k n p hkn hp hd
  induction k with
  | zero =>
    exact ⟨0, le_rfl, by simpa using hd⟩
  | succ k ih =>
    rw [Nat.descFactorial_succ] at hd
    rcases hp.dvd_mul.mp hd with hlast | hprev
    · exact ⟨k + 1, le_rfl, hlast⟩
    · obtain ⟨i, hi, hdiv⟩ := ih (by omega) hprev
      exact ⟨i, hi.trans (Nat.le_succ k), hdiv⟩
