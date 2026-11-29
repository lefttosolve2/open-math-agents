import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R2.H2.R1.H1
-- Credit: @trnorga

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro p n hp ⟨j, hj, h⟩
  have hp1 := hp.one_lt
  induction j, hj using Nat.le_induction generalizing n with
  | base => exact Or.inl (by simpa using h)
  | succ j hj ih =>
    rw [Nat.mod_pow_succ] at h
    by_cases hd : p ≤ 2 * (n / p ^ j % p)
    · exact Or.inr ⟨j, hj, hd⟩
    · apply ih n
      have hq : 0 < p ^ j := pow_pos (by omega) j
      rw [pow_succ] at h
      nlinarith
