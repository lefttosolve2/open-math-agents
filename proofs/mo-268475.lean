import OMAStatements.S_mo_268475
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

-- Problem: SL_2-maps between symmetric powers in characteristic 2 (MathOverflow 268475)
-- Upstream: formal-conjectures statements/mo-268475.lean (declaration OMA.S_mo_268475.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- φ is the e₀e₁-coefficient. Evaluating at x = (1,0), (0,1), (1,1) gives
-- β' = 2αac + β(ad + bc) + 2γbd, which is β·det g = β in characteristic 2.

open OMA.S_mo_268475 in
theorem OMA.solution : type_of% @OMA.S_mo_268475.main := by
  intro k _ _ _
  refine ⟨LinearMap.proj 1, ?_, ?_⟩
  · intro h
    have := LinearMap.congr_fun h (Pi.single 1 1)
    simp at this
  · intro g f f' h
    have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
    have hdet := g.2
    rw [Matrix.det_fin_two] at hdet
    have e1 := h ![1, 0]
    have e2 := h ![0, 1]
    have e3 := h ![1, 1]
    simp only [quad, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.head_cons,
      mul_one, mul_zero, add_zero, zero_add, one_pow, zero_pow two_ne_zero, ne_eq] at e1 e2 e3
    simp only [LinearMap.proj_apply]
    linear_combination e3 - e1 - e2 + f 1 * hdet +
      (f 0 * g 0 0 * g 1 0 + f 1 * g 0 1 * g 1 0 + f 2 * g 0 1 * g 1 1) * h2
