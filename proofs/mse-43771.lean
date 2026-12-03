import OMAStatements.S_mse_43771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_43771.main := by
  intro α X Y U h
  ext x
  simp only [Set.mem_diff, Set.mem_inter_iff]
  constructor
  · rintro ⟨hy, hu⟩
    exact ⟨hy, h hy, hu⟩
  · rintro ⟨hy, _, hu⟩
    exact ⟨hy, hu⟩
