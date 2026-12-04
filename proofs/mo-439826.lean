import OMAStatements.S_mo_439826

namespace OMA.P_mo_439826
open OMA.S_mo_439826

theorem solution :
    (∀ v : Fin 4 → ℤ, v 1 = 2*v 0 → v 3 = -2*v 2 →
      2*(v 0*v 1+v 2*v 3) ≠ -2) ∧
    (∀ (m : ℤ), m ≠ 0 → ∀ v : Fin 4 → ℤ,
      m*v 1 = 2*(m*v 0) → m*v 3 = -2*(m*v 2) →
      v 1 = 2*v 0 ∧ v 3 = -2*v 2) := by
  constructor
  · intro v h1 h3
    have h : 2 * (v 0 * v 1 + v 2 * v 3) = 4 * (v 0 * v 0 - v 2 * v 2) := by
      rw [h1, h3]; ring
    omega
  · intro m hm v h1 h3
    constructor
    · apply mul_left_cancel₀ hm; linarith
    · apply mul_left_cancel₀ hm; linarith

end OMA.P_mo_439826

theorem OMA.solution : type_of% @OMA.S_mo_439826.main := OMA.P_mo_439826.solution
