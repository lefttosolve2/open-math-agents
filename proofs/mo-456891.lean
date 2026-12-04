import OMAStatements.S_mo_456891
import Mathlib

-- Problem: mo-456891, the double sum of f (x + y) over a finite group is |G| times the sum of f
-- Upstream: formal-conjectures statements/mo-456891.lean:0 (declaration OMA.S_mo_456891.main)
-- Credit: @daniel0tgc (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_456891.main := by
  intro G _ _ f
  have h : ∀ x : G, ∑ y : G, f (x + y) = ∑ z : G, f z := fun x =>
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun y => rfl)
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
