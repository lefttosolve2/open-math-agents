import OMAStatements.S_mo_332885

theorem OMA.solution : type_of% @OMA.S_mo_332885.main := by
  refine ⟨⟨⟨1, 1⟩, rfl, by decide⟩, fun z h => ?_⟩
  have hn : z.re ^ 2 - 3 * z.im ^ 2 = -1 := by simpa [Zsqrtd.norm, sq, mul_assoc] using h
  have hmod : z.re ^ 2 % 3 = 0 ∨ z.re ^ 2 % 3 = 1 := by
    have : z.re % 3 = 0 ∨ z.re % 3 = 1 ∨ z.re % 3 = 2 := by omega
    have hdiv : z.re = 3 * (z.re / 3) + z.re % 3 := by omega
    have hsq : z.re ^ 2 = 3 * (3 * (z.re / 3) ^ 2 + 2 * (z.re / 3) * (z.re % 3)) + (z.re % 3) ^ 2 := by
      conv_lhs => rw [hdiv]
      ring
    rcases this with h0 | h1 | h2 <;> [rw [h0] at hsq; rw [h1] at hsq; rw [h2] at hsq] <;> omega
  omega
