import OMAStatements.S_mo_328600
import Mathlib

open OMA.S_mo_328600


theorem OMA.solution : type_of% @OMA.S_mo_328600.main := by
  intro x y z
  have hd : (!![x,0;0,x] : Matrix (Fin 2) (Fin 2) ℂ).det = x^2 := by
    rw [Matrix.det_fin_two_of]; ring
  refine ⟨hd, fun hx => by rw [hd]; exact pow_ne_zero 2 hx, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hx : x = 0
    · left; exact hx
    · right; exact ⟨(mul_eq_zero.1 h1).resolve_left hx, (mul_eq_zero.1 h2).resolve_left hx⟩
  · rintro (rfl | ⟨rfl, rfl⟩) <;> simp
