import OMAStatements.S_mo_332826
import Mathlib

open scoped Gradient
open OMA.S_mo_332826


theorem OMA.solution : type_of% @OMA.S_mo_332826.main := by
  intro f
  refine ⟨fun _ => f 0 + 1, ?_, ?_⟩
  · intro h; have := congrFun h 0; simp at this
  · intro x
    rw [gradient_fun_const']
    refine ⟨by simp, ?_⟩
    rw [show (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : EuclideanSpace ℝ (Fin 3))) = 0 from rfl,
      VectorField.lieBracket_zero_right]
    rfl
