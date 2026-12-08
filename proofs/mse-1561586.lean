import OMAStatements.S_mse_1561586
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1561586.main := by
  rintro ⟨e, he⟩
  have h0 : e = 0 := by
    have h1 := (he e).1
    rw [cross_self] at h1
    exact h1.symm
  have h1 := (he ![1, 0, 0]).1
  have h2 := congrFun h1 0
  rw [h0] at h2
  simp at h2
