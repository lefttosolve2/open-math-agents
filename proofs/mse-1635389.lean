import OMAStatements.S_mse_1635389
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1635389.main := by
  intro G _ _ H K h
  have hK0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hrel : H.relIndex K = H.index := by
    have e := Subgroup.relIndex_mul_index (H := H ⊓ K) (K := K) inf_le_right
    rw [Subgroup.inf_relIndex_right, h] at e
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hK0) e
  have hstab : MulAction.stabilizer K ((1 : G) : G ⧸ H) = H.subgroupOf K := by
    ext k
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
    show ((k : G) • ((1 : G) : G ⧸ H)) = _ ↔ _
    rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
    simp
  have horb : (MulAction.orbit K ((1 : G) : G ⧸ H)).ncard = Nat.card (G ⧸ H) := by
    rw [← MulAction.index_stabilizer, hstab]
    exact hrel.trans (Subgroup.index_eq_card H)
  have huniv : MulAction.orbit K ((1 : G) : G ⧸ H) = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, horb]
  intro g
  have hg : ((g⁻¹ : G) : G ⧸ H) ∈ MulAction.orbit K ((1 : G) : G ⧸ H) := by
    rw [huniv]; trivial
  obtain ⟨k, hk⟩ := hg
  change ((k : G) • ((1 : G) : G ⧸ H)) = _ at hk
  rw [MulAction.Quotient.smul_mk, QuotientGroup.eq] at hk
  refine ⟨g * (k : G), ?_, (k : G)⁻¹, K.inv_mem k.2, by group⟩
  have h' := H.inv_mem hk
  simpa [mul_inv_rev] using h'
