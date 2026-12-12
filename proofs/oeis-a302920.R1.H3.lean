import OMAReductions.R_oeis_a302920_R1

theorem OMA.solution : OMA.R_oeis_a302920_R1.H3 := by
  rintro m n ⟨a, b, ha⟩ ⟨c, d, hc⟩
  refine ⟨a * c - 2 * b * d, a * d + b * c, ?_⟩
  rw [Nat.cast_mul, ← ha, ← hc]
  ring
