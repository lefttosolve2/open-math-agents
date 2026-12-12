import Mathlib

/-!
# Commuting with A + B and AB does not force commuting with A and B

The question asks: for complex `n × n` matrices `A, B, C`, if `C` commutes with `A + B` and with `AB`, must `C` commute with `A` and `B`?
Formalized here as the answer "no", refuted by a `2 × 2` complex counterexample: `A = [[0,1],[0,0]]`, `B = -A`, `C = [[1,0],[0,0]]`.

Source: https://math.stackexchange.com/questions/4153737
-/

namespace OMA.S_mse_4153737

theorem main : ¬ ∀ A B C : Matrix (Fin 2) (Fin 2) ℂ, C * (A + B) = (A + B) * C → C * (A * B) = (A * B) * C → C * A = A * C ∧ C * B = B * C := by
  sorry

end OMA.S_mse_4153737
