import OMAStatements.S_mo_315142
import Mathlib

private theorem signed_sum (E I : Type) [AddCommGroup E] [Module ℚ E] [Fintype I]
    (r : I → E) (w : E ≃ₗ[ℚ] E) (σ : Equiv.Perm I)
    (n : I → Prop) [DecidablePred n]
    (h : ∀ i, w (r i) = if n i then -r (σ i) else r (σ i)) :
    w (∑ i, r i) = (∑ i, r i) - (2 : ℚ) • (∑ i, if n i then r (σ i) else 0) := by
  rw [map_sum]
  simp_rw [h]
  have he : ∀ i, (if n i then -r (σ i) else r (σ i)) =
      r (σ i) - (2 : ℚ) • (if n i then r (σ i) else 0) := by
    intro i
    split_ifs <;> module
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [Equiv.sum_comp σ]

theorem OMA.solution : type_of% @OMA.S_mo_315142.main := by
  intro E I J _ _ _ _ even odd w σ τ ne no _ _ he ho ρ
  have hE := signed_sum E I even w σ ne he
  have hO := signed_sum E J odd w τ no ho
  dsimp [ρ]
  rw [map_smul, map_sub, hE, hO]
  module
