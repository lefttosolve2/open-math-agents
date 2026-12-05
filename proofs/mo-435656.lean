import OMAStatements.S_mo_435656
import Mathlib

open scoped commutatorElement in
theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  refine ⟨?_, by simp⟩
  intro G _ ⟨c, hc⟩
  have h1 : ∀ a b : G, ⁅a, b⁆ = 1 := by
    intro a b
    rw [hc a b, ← hc 1 1]
    simp [commutatorElement_def]
  rw [commutator, Subgroup.commutator_def, Subgroup.closure_eq_bot_iff]
  rintro _ ⟨a, _, b, _, rfl⟩
  exact h1 a b
