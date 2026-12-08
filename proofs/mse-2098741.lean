import OMAStatements.S_mse_2098741
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2098741.main := by
  refine ⟨?_, ⟨11, 9, by norm_num⟩, ⟨162, 8, by norm_num⟩, ⟨10, 9, by norm_num⟩, ⟨9, 9, by norm_num⟩⟩
  rintro ⟨x, y, h⟩
  have h11 := congrArg (Int.cast : ℤ → ZMod 11) h
  push_cast at h11
  generalize (x : ZMod 11) = u at h11
  generalize (y : ZMod 11) = v at h11
  revert u v
  decide
