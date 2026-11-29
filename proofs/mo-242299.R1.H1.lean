import OMAReductions.R_mo_242299_R1
import Mathlib
-- Credit: @LordMike

/-! For normal `H`, take `Γ = G / H`; overgroups of `H` correspond to subgroups of `G / H`. -/

theorem OMA.solution : OMA.R_mo_242299_R1.H1 := by
  intro G _ _ H hH
  refine ⟨G ⧸ H, inferInstance, (Subgroup.index_eq_card H).symm, ?_⟩
  exact (Nat.card_congr (QuotientGroup.comapMk'OrderIso H).toEquiv).ge
