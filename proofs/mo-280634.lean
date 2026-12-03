import OMAStatements.S_mo_280634

namespace OMA.P_mo_280634

open OMA.S_mo_280634
open Polynomial

theorem solution : ∀ t : ℚ,
  (f t).eval 1 = 0 ∧ (f t).derivative.eval 1 = 0 ∧
  (f t).derivative.derivative.eval 1 = 12*(t-1) ∧
  (f 1).derivative.derivative.derivative.eval 1 = -36 := by
  intro t
  have hf : f t = (X - 1) ^ 2 * (X * (X - 2) * (X - 3) * (X - 4) * (X - C t)) := by
    unfold f; ring
  have h1 : f 1 = (X - 1) ^ 3 * (X * (X - 2) * (X - 3) * (X - 4)) := by
    unfold f; simp only [map_one]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hf]
  · rw [hf]
    simp [derivative_mul, derivative_pow]
  · rw [hf]
    simp [derivative_mul, derivative_pow, derivative_add, derivative_sub,
      derivative_X, derivative_C]
    ring
  · rw [h1]
    simp [derivative_mul, derivative_pow, derivative_add, derivative_sub,
      derivative_X, derivative_C]
    ring

end OMA.P_mo_280634

theorem OMA.solution : type_of% @OMA.S_mo_280634.main := OMA.P_mo_280634.solution
