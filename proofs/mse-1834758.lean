import OMAStatements.S_mse_1834758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1834758.main := by
  intro α β f
  refine ⟨Set.range f, Set.rangeFactorization f, Subtype.val, ?_, Subtype.coe_injective, rfl⟩
  rintro ⟨b, a, rfl⟩
  exact ⟨a, rfl⟩
