import OMAStatements.S_mo_332826
import Mathlib

open OMA.S_mo_332826

theorem OMA.solution : type_of% @OMA.S_mo_332826.main := by
  intro f
  refine ⟨fun _ => f 0 + 1, ?_, fun x => ?_⟩
  · intro h
    have := congrFun h 0
    linarith
  · rw [gradient_fun_const']
    have h0 : (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : EuclideanSpace ℝ (Fin 3))) = 0 := rfl
    rw [h0, VectorField.lieBracket_zero_right]
    simp
