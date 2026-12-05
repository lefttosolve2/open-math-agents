import OMAStatements.S_mse_201315
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_201315.main := by
  rintro m n rfl ⟨k, hk⟩
  have h4 : ((m ^ 2 + 2 : ℕ) : ZMod 4) = ((k ^ 2 : ℕ) : ZMod 4) := by rw [hk]
  push_cast at h4
  generalize (m : ZMod 4) = a at h4
  generalize (k : ZMod 4) = b at h4
  revert a b
  decide
