import OMAStatements.S_mo_229904
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

-- Problem: the A₂ Chevalley relation in the unitriangular 3 × 3 matrices (MathOverflow 229904)
-- Proof: multiply out. Both sides have (1,3) entry ab and (2,3) entry b (as bc/(a+c) + ab/(a+c));
-- the (1,2) entries are a + c on the left and the middle parameter on the right, which is
-- 3 ≠ 6 for (a, b, c) = (1, 2, 5) as written.

open OMA.S_mo_229904 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_229904.main := by
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := congrFun (congrFun (h 1 2 5 (by norm_num)) 0) 1
    simp [x₁, x₂, mul_apply, Fin.sum_univ_three] at h1
    have h2 := congrArg Complex.re h1
    norm_num at h2
  · intro a b c hac
    have hinv : (a + c) * (a + c)⁻¹ = 1 := mul_inv_cancel₀ hac
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [x₁, x₂, mul_apply, Fin.sum_univ_three] <;> first | linear_combination (-(a * b)) * hinv | linear_combination (-b) * hinv | ring
