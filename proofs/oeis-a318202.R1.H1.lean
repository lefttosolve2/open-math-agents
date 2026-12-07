import OMAReductions.R_oeis_a318202_R1

private abbrev T (q : ℕ) : Prop := q.Prime ∧ ((q + 2).Prime ∨ (q - 2).Prime)
set_option maxHeartbeats 0 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
theorem OMA.solution : OMA.R_oeis_a318202_R1.H1 := by
  have : ∀ p < 401, 11 ≤ p → p.Prime → ∃ a < 12, ∃ b < 198, a + b ≤ p ∧ T a ∧ T b ∧ T (p - a - b) := by
    decide +kernel
  intro p h hp c
  obtain ⟨a, -, b, -, e, f, g, i⟩ := this p (by omega) c hp
  exact ⟨a, b, _, f, g, i, by omega⟩
