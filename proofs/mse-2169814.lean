import OMAStatements.S_mse_2169814
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2169814.main := by
  intro z
  exact ⟨z.re, z.im, (Complex.re_add_im z).symm⟩
