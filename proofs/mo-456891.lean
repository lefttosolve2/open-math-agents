import OMAStatements.S_mo_456891
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

theorem OMA.solution : type_of% @OMA.S_mo_456891.main := by
  intro G _ _ f
  have hinner : ∀ x : G, ∑ y : G, f (x + y) = ∑ z : G, f z := fun x =>
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  simp [hinner]
