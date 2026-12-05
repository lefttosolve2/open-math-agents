import OMAStatements.S_mo_328600
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_328600.main := by
  intro x y z
  have hdet : (!![x, 0; 0, x] : Matrix (Fin 2) (Fin 2) ℂ).det = x ^ 2 := by
    simp [Matrix.det_fin_two, sq]
  refine ⟨hdet, fun hx => ?_, ?_⟩
  · rw [hdet]
    exact pow_ne_zero 2 hx
  · constructor
    · rintro ⟨hxy, hxz⟩
      rcases mul_eq_zero.mp hxy with hx | hy
      · exact Or.inl hx
      · rcases mul_eq_zero.mp hxz with hx | hz
        · exact Or.inl hx
        · exact Or.inr ⟨hy, hz⟩
    · rintro (rfl | ⟨rfl, rfl⟩) <;> simp
