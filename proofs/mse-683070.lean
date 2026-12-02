import OMAStatements.S_mse_683070
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_683070.main := by
  intro a b c ha hb h
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hb
  have h4 : (((2 * k + 1) ^ 2 + (2 * l + 1) ^ 2 : ℤ) : ZMod 4) = ((c ^ 2 : ℤ) : ZMod 4) := by rw [h]
  push_cast at h4
  generalize (k : ZMod 4) = x at h4
  generalize (l : ZMod 4) = y at h4
  generalize (c : ZMod 4) = z at h4
  revert x y z h4
  decide
