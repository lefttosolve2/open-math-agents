import OMAStatements.S_mo_56749
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_56749.main := by
  intro m n t
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    omega
  · intro ht
    by_cases htm : t ≤ m
    · exact ⟨t, 0, htm, Nat.zero_le _, by simp⟩
    · refine ⟨m, t - m, Nat.le_refl _, ?_, ?_⟩
      · omega
      · omega
