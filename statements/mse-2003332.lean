import Mathlib

/-!
# {(1,1,4), (1,1,3), (1,−1,2)} is a basis of ℝ³

The question: prove that `B = {(1,1,4), (1,1,3), (1,−1,2)}` is a basis of `ℝ³`. Formalized with `ℝ³` as `Fin 3 → ℝ`: the three vectors are linearly independent and span the whole space. Independence comes from the linear system; spanning follows because three independent vectors in a 3-dimensional space span it.

Source: https://math.stackexchange.com/questions/2003332
-/

namespace OMA.S_mse_2003332

theorem main : LinearIndependent ℝ ![![(1 : ℝ), 1, 4], ![1, 1, 3], ![1, -1, 2]] ∧ Submodule.span ℝ (Set.range ![![(1 : ℝ), 1, 4], ![1, 1, 3], ![1, -1, 2]]) = ⊤ := by
  sorry

end OMA.S_mse_2003332
