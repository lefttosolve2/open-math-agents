import OMAStatements.S_mo_429175
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  have hx : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := by
    intro h
    have := congr_fun h 0
    simp at this
  by_cases hB : B 0 0 = 0 ∧ A 0 0 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ![1, 0, 0], hx, ?_⟩
    simp [Fin.sum_univ_three, hB.2]
  · refine ⟨B 0 0, A 0 0, ?_, ![1, 0, 0], hx, ?_⟩
    · by_contra h
      push Not at h
      exact hB h
    · simp [Fin.sum_univ_three] <;> ring
