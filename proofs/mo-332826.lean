import OMAStatements.S_mo_332826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_332826.main := by
  intro f
  have hg : gradient (fun _ : EuclideanSpace ℝ (Fin 3) => f 0 + 1) = 0 := by
    funext x
    simp [gradient_fun_const]
  refine ⟨fun _ => f 0 + 1, ?_, fun x => ⟨?_, ?_⟩⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · rw [hg]
    simp
  · rw [hg, VectorField.lieBracket_zero_right]
    rfl
