import OMAReductions.R_oeis_a034918_R1_H2_R1

/-! Step `oeis-a034918.R1.H2.R1.H1`: seed persymmetric Hadamard matrices `!![1]` and
`!![1, -1; 1, 1]`. -/

theorem OMA.solution : OMA.R_oeis_a034918_R1_H2_R1.H1 := by
  have h1 : (1 : ℤ) ∈ unitary ℤ := by simp [unitary]
  have hm1 : (-1 : ℤ) ∈ unitary ℤ := by simp [unitary]
  intro k hk
  interval_cases k
  · refine ⟨!![1], ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j; fin_cases i; fin_cases j; rfl
    · intro i j; fin_cases i; fin_cases j; exact h1
    · decide
    · decide
    · decide
  · refine ⟨!![1, -1; 1, 1], ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> rfl
    · intro i j; fin_cases i <;> fin_cases j <;> simp [h1, hm1]
    · decide
    · decide
    · decide