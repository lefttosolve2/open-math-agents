import OMAStatements.S_mo_328600
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_328600.main := by
  intro x y z
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two]
    ring
  · intro hx
    simp [Matrix.det_fin_two, hx]
  · constructor
    · rintro ⟨h1, h2⟩
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr ⟨(mul_eq_zero.mp h1).resolve_left hx, (mul_eq_zero.mp h2).resolve_left hx⟩
    · rintro (rfl | ⟨rfl, rfl⟩) <;> simp
