import OMAStatements.S_mo_256260
import Mathlib

namespace OMA.P256260

theorem open_of_local {K : Type*} (S : Set (Set K)) (U : Set K)
    (h : ∀ b ∈ U, ∃ V ∈ S, b ∈ V ∧ V ⊆ U) : @IsOpen K (TopologicalSpace.generateFrom S) U := by
  letI : TopologicalSpace K := TopologicalSpace.generateFrom S
  rw [isOpen_iff_forall_mem_open]
  intro b hb
  obtain ⟨V, hV, hbV, hVU⟩ := h b hb
  exact ⟨V, hVU, TopologicalSpace.isOpen_generateFrom_of_mem hV, hbV⟩

theorem exists_lt_one {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] [Nontrivial Γ₀ˣ] :
    ∃ u : Γ₀ˣ, (u : Γ₀) < 1 := by
  obtain ⟨u, hu⟩ := exists_ne (1 : Γ₀ˣ)
  have hu' : (u : Γ₀) ≠ 1 := by
    intro h; apply hu; ext; simpa using h
  rcases lt_or_gt_of_ne hu' with h | h
  · exact ⟨u, h⟩
  · refine ⟨u⁻¹, ?_⟩
    rw [Units.val_inv_eq_inv_val]
    exact inv_lt_one_of_one_lt₀ h

end OMA.P256260

theorem OMA.solution : type_of% @OMA.S_mo_256260.main := by
  intro K Γ₀ _ _ _ v
  apply le_antisymm
  · apply le_generateFrom
    rintro U ⟨a, r, rfl⟩
    apply OMA.P256260.open_of_local
    intro b hb
    refine ⟨{x : K | v (x - b) < (r : Γ₀)}, ⟨b, r, rfl⟩, ?_, ?_⟩
    · simp
    · intro x hx
      simp only [Set.mem_setOf_eq] at hx hb ⊢
      have : x - a = (x - b) + (b - a) := by ring
      rw [this]
      exact le_trans (v.map_add _ _) (max_le hx.le hb)
  · apply le_generateFrom
    rintro U ⟨a, r, rfl⟩
    apply OMA.P256260.open_of_local
    intro b hb
    simp only [Set.mem_setOf_eq] at hb
    by_cases h0 : v (b - a) = 0
    · obtain ⟨u, hu⟩ := OMA.P256260.exists_lt_one (Γ₀ := Γ₀)
      refine ⟨{x : K | v (x - b) ≤ ((u * r : Γ₀ˣ) : Γ₀)}, ⟨b, u * r, rfl⟩, ?_, ?_⟩
      · simp
      · intro x hx
        simp only [Set.mem_setOf_eq, Units.val_mul] at hx ⊢
        have hlt : (u : Γ₀) * r < r := by
          have := mul_lt_mul_of_pos_right hu (show (0 : Γ₀) < r from zero_lt_iff.mpr r.ne_zero)
          simpa using this
        have : x - a = (x - b) + (b - a) := by ring
        rw [this]
        exact lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt hx hlt) (h0 ▸ hb))
    · refine ⟨{x : K | v (x - b) ≤ ((Units.mk0 _ h0 : Γ₀ˣ) : Γ₀)}, ⟨b, _, rfl⟩, ?_, ?_⟩
      · simp
      · intro x hx
        simp only [Set.mem_setOf_eq, Units.val_mk0] at hx ⊢
        have : x - a = (x - b) + (b - a) := by ring
        rw [this]
        exact lt_of_le_of_lt (v.map_add _ _) (max_lt (lt_of_le_of_lt hx hb) hb)

