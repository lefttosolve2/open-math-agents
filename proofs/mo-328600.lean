import OMAStatements.S_mo_328600

namespace OMA.P_mo_328600
open OMA.S_mo_328600 Matrix

theorem solution : ∀ x y z : ℂ,
  (!![x,0;0,x] : Matrix (Fin 2) (Fin 2) ℂ).det = x^2 ∧
  (x ≠ 0 → (!![x,0;0,x] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0) ∧
  ((x*y=0 ∧ x*z=0) ↔ x=0 ∨ (y=0 ∧ z=0)) := by
  intro x y z
  have hdet : (!![x, 0; 0, x] : Matrix (Fin 2) (Fin 2) ℂ).det = x ^ 2 := by
    simp [Matrix.det_fin_two, sq]
  refine ⟨hdet, fun hx => by rw [hdet]; exact pow_ne_zero 2 hx, ?_⟩
  constructor
  · rintro ⟨hxy, hxz⟩
    by_cases hx : x = 0
    · exact Or.inl hx
    · exact Or.inr ⟨(mul_eq_zero.mp hxy).resolve_left hx, (mul_eq_zero.mp hxz).resolve_left hx⟩
  · rintro (rfl | ⟨rfl, rfl⟩) <;> simp

end OMA.P_mo_328600

theorem OMA.solution : type_of% @OMA.S_mo_328600.main := OMA.P_mo_328600.solution
