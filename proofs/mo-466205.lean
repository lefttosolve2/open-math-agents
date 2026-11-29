import OMAStatements.S_mo_466205
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466205.main := by
  refine ⟨Set.range (Int.cast : ℤ → ℝ), ?_, fun x => ⟨round x, ⟨round x, rfl⟩, abs_sub_round x⟩⟩
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
  have hmn : m ≠ n := fun h => hne (by rw [h])
  have : (1 : ℤ) ≤ |m - n| := Int.one_le_abs (sub_ne_zero.mpr hmn)
  exact_mod_cast this
