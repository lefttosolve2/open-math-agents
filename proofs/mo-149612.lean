import OMAStatements.S_mo_149612
import Mathlib

-- Problem: mo-149612
-- Upstream: https://mathoverflow.net/questions/149612
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux149612

lemma mod25 : ∀ a b : ZMod 25,
    a ^ 3 + 3 * a ^ 2 * b - 33 * a * b ^ 2 - 113 * b ^ 3 ≠ 15 ∧
    a ^ 3 + 3 * a ^ 2 * b - 33 * a * b ^ 2 - 113 * b ^ 3 ≠ -15 := by decide

end OMA.Aux149612

theorem OMA.solution : type_of% @OMA.S_mo_149612.main := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro p q r s _ ε hε h
  have h1 := h 0 1
  simp only [OMA.S_mo_149612.cubic] at h1
  have h2 := congrArg (Int.cast : ℤ → ZMod 25) h1
  push_cast at h2
  obtain ⟨ha, hb⟩ := OMA.Aux149612.mod25 (q : ZMod 25) (s : ZMod 25)
  rcases hε with rfl | rfl
  · apply hb; rw [← sub_eq_zero] at h2 ⊢; rw [← h2]; ring
  · apply ha; rw [← sub_eq_zero] at h2 ⊢; rw [← h2]; ring
