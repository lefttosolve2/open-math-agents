import OMAStatements.S_mo_194272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194272.main := by
  refine ⟨?_, ?_⟩
  · intro v hv
    rcases abs_eq (zero_le_one) |>.1 hv with h | h
    · exact Or.inl h
    · exact Or.inr h
  · intro a b
    rw [Real.volume_Icc, max_sub_min_eq_abs]
    congr 2
    ring
