import OMAStatements.S_mo_332826
import Mathlib

open scoped Gradient

 theorem OMA.solution : type_of% @OMA.S_mo_332826.main := by
  intro f
  by_cases h : f = 0
  · refine ⟨fun _ => 1, ?_, ?_⟩
    · intro he
      have hx := congrFun he (0 : EuclideanSpace ℝ (Fin 3))
      simp [h] at hx
    · intro x
      constructor
      · simp
      · have hg : (∇ (fun _ : EuclideanSpace ℝ (Fin 3) => (1 : ℝ))) = 0 := by
          funext y
          simp
        rw [hg]
        simp
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · intro he
      apply h
      funext x
      have hx := congrFun he x
      simpa using hx.symm
    · intro x
      constructor
      · simp
      · have hg : (∇ (fun _ : EuclideanSpace ℝ (Fin 3) => (0 : ℝ))) = 0 := by
          funext y
          simp
        rw [hg]
        simp
