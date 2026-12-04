import OMAStatements.S_mo_328600
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_328600.main := by
  intro x y z
  have hd : (!![x,0;0,x] : Matrix (Fin 2) (Fin 2) ℂ).det = x^2 := by
    rw [Matrix.det_fin_two_of]; ring
  refine ⟨hd, fun hx => by rw [hd]; exact pow_ne_zero 2 hx, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ⟨(mul_eq_zero.mp h1).resolve_left hx, (mul_eq_zero.mp h2).resolve_left hx⟩
  · rintro (h | ⟨h1, h2⟩)
    · simp [h]
    · simp [h1, h2]
