import OMAReductions.R_Erdos1055_erdos_1055_R1

-- Step Erdos1055.erdos_1055.R1.H3
/-! For each class, iterating the amplification from the seed produces a member `≥ a` for every
bound `a`, so the set of primes of that class is not bounded above. -/

theorem OMA.solution : OMA.R_Erdos1055_erdos_1055_R1.H3 := by
  intro hseed hamp r
  obtain ⟨p0, hp0, hc0⟩ := hseed r
  have key : ∀ a : ℕ, ∃ q, (q.Prime ∧ Erdos1055.IsOfClass r q) ∧ a ≤ q := by
    intro a
    induction a with
    | zero => exact ⟨p0, ⟨hp0, hc0⟩, Nat.zero_le _⟩
    | succ a ih =>
      obtain ⟨q, hq, haq⟩ := ih
      obtain ⟨q', hlt, hq'p, hq'c⟩ := hamp r q hq
      exact ⟨q', ⟨hq'p, hq'c⟩, by omega⟩
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨q, hq, hBq⟩ := key (B + 1)
  have := hB hq
  omega
