import OMAStatements.S_mo_252607

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_252607.main := by
  intro Ω _ μ _ d X t B h
  rw [show {ω : Ω | ∃ i, t ≤ |X i ω|} = ⋃ i, {ω | t ≤ |X i ω|} by
    ext ω
    simp]
  calc
    μ.real (⋃ i, {ω | t ≤ |X i ω|}) ≤ ∑ i : Fin d, μ.real {ω | t ≤ |X i ω|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin d, B := Finset.sum_le_sum fun i _ => h i
    _ = (d : ℝ) * B := by simp
