import OMAStatements.S_mo_329929
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_329929.main := by
  intro M hM
  refine ⟨fun x _ => (M + 1) * x, by simp, fun x y => ⟨?_, ?_, by ring⟩, ?_⟩
  · have h := (hasDerivAt_id x).const_mul (M + 1)
    simpa using h
  · exact hasDerivAt_const y _
  · have h : |M + 1| = M + 1 := abs_of_nonneg (by linarith)
    simp [h]
