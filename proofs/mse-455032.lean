import OMAStatements.S_mse_455032
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_455032.main := by
  refine ⟨?_, ?_⟩
  · haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact Field.toIsField _
  · intro h
    obtain ⟨b, hb⟩ := h.mul_inv_cancel (a := (2 : ZMod 6)) (by decide)
    have h2 : ∀ b : ZMod 6, (2 : ZMod 6) * b ≠ 1 := by decide
    exact h2 b hb
