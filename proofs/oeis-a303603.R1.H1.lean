import OMAReductions.R_oeis_a303603_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a303603_R1.H1 := fun n h k =>
  have ⟨p, _, e, f, g⟩ := (by decide +kernel : ∀ n ≤ 300, 4 ≤ n → ∃ p < 48, p.Prime ∧ (2 * n - p).Prime ∧ p < 2 * n - p) n h k
  ⟨p, _, e, f, g, by omega⟩
