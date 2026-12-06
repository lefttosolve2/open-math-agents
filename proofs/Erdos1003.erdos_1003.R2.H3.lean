import OMAReductions.R_Erdos1003_erdos_1003_R2

-- Step Erdos1003.erdos_1003.R2.H3
/-! Iterating the amplification from the seed produces, for every bound `a`, a solution `≥ a`,
so the solution set is not bounded above. -/

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R2.H3 := by
  intro hseed hamp
  obtain ⟨n0, h0⟩ := hseed
  have key : ∀ a : ℕ, ∃ b, Nat.totient b = Nat.totient (b + 1) ∧ a ≤ b := by
    intro a
    induction a with
    | zero => exact ⟨n0, h0, Nat.zero_le _⟩
    | succ a ih =>
      obtain ⟨b, hb, hab⟩ := ih
      obtain ⟨m, hbm, hm⟩ := hamp b hb
      exact ⟨m, hm, by omega⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨b, hb, hBb⟩ := key (B + 1)
  have := hB hb
  omega
