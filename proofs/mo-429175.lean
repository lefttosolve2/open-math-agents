import OMAStatements.S_mo_429175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_429175.main := by
  intro A B
  have key : ∀ u v : ℤ, (∑ i : Fin 3, ∑ j : Fin 3,
      (![1, 0, 0] : Fin 3 → ℚ) i * ((u : ℚ) * (A i j : ℚ) - (v : ℚ) * (B i j : ℚ)) *
        (![1, 0, 0] : Fin 3 → ℚ) j) = (u : ℚ) * (A 0 0 : ℚ) - (v : ℚ) * (B 0 0 : ℚ) := by
    intro u v
    simp [Fin.sum_univ_three]
  have hx : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  by_cases h0 : A 0 0 = 0 ∧ B 0 0 = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, ![1, 0, 0], hx, ?_⟩
    rw [key]
    simp [h0.1]
  · refine ⟨B 0 0, A 0 0, ?_, ![1, 0, 0], hx, ?_⟩
    · by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      exact h0 ⟨hcon.2, hcon.1⟩
    · rw [key]
      ring
