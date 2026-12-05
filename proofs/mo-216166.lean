import OMAStatements.S_mo_216166

namespace OMA.P_mo_216166

open OMA.S_mo_216166 Polynomial

theorem solution :
    let bracket := fun p q : Polynomial ℂ => p * q.derivative - q * p.derivative
    bracket 1 X = 1 ∧ bracket X (X ^ 2) = X ^ 2 ∧ bracket 1 (X ^ 2) = 2 * X := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [Polynomial.derivative_pow, Polynomial.derivative_X, Polynomial.derivative_one, map_ofNat] <;>
    ring

end OMA.P_mo_216166

theorem OMA.solution : type_of% @OMA.S_mo_216166.main := OMA.P_mo_216166.solution
