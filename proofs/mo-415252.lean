import OMAStatements.S_mo_415252

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_415252.main := by
  intro t ht ht'
  have hset : {u : ℝ | u ∈ Set.Icc (0 : ℝ) 1 ∧ t ≤ min u (1 - u)} = Set.Icc t (1 - t) := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith, by linarith⟩, h1, by linarith⟩
  rw [hset, Real.volume_Icc]
  congr 1
  ring
