import OMAReductions.R_Erdos396_erdos_396_R5_H3_R1

-- Credit: @Oceanswave
/-! Falling factorial prime divisibility equivalence (`Erdos396.erdos_396.R5.H3.R1.H1`). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R5_H3_R1.H1 := by
  intro n k p hp hk
  clear hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, hp.dvd_mul, ih]
    constructor
    · rintro (h | ⟨i, hik, hi⟩)
      · exact ⟨k + 1, le_rfl, h⟩
      · exact ⟨i, by omega, hi⟩
    · rintro ⟨i, hik, hi⟩
      rcases eq_or_lt_of_le hik with rfl | hlt
      · exact Or.inl hi
      · exact Or.inr ⟨i, by omega, hi⟩
