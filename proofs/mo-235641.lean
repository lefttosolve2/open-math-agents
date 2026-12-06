import OMAStatements.S_mo_235641
import Mathlib


-- Problem: A question about probabilistic graphical models
-- Upstream: formal-conjectures statements/mo-235641.lean:0 (declaration OMA.S_mo_235641.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_235641.main := by
  intro I J K _ _ _ p q A C B h k
  have e : ∀ (r : I → ℝ) (M : I → J → ℝ),
      ∑ i, ∑ j, r i * M i j * B j k = ∑ j, (∑ i, r i * M i j) * B j k := by
    intro r M
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [e p A, e q C]
  simp_rw [h]

