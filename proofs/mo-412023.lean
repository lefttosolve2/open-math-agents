import OMAStatements.S_mo_412023
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412023.main := by
  intro G _ k hk x
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h : derivedSeries G (n + 1) = ⊥ := by
    rw [derivedSeries_succ, eq_bot_iff, Subgroup.commutator_le]
    intro g₁ _ g₂ _
    rw [Subgroup.mem_bot, commutatorElement_def, mul_comm g₁ g₂, mul_inv_cancel_right,
      mul_inv_cancel]
  rw [h, Subgroup.mem_bot]
