import OMAStatements.S_mo_328600
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_328600.main := by
  intro x y z
  have hd : (!![x,0;0,x] : Matrix (Fin 2) (Fin 2) ℂ).det = x^2 := by
    simp [Matrix.det_fin_two, pow_two]
  refine ⟨hd, ?_, ?_⟩
  · intro hx; rw [hd]; exact pow_ne_zero _ hx
  · constructor
    · rintro ⟨hy,hz⟩
      by_cases hx : x=0
      · exact Or.inl hx
      · exact Or.inr ⟨(mul_eq_zero.mp hy).resolve_left hx,
          (mul_eq_zero.mp hz).resolve_left hx⟩
    · rintro (hx | ⟨hy,hz⟩)
      · simp [hx]
      · simp [hy,hz]