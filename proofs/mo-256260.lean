import OMAStatements.S_mo_256260

open OMA.S_mo_256260 in
theorem OMA.solution : type_of% @OMA.S_mo_256260.main := by
  intro K Γ₀ _ _ _ v
  have tri : ∀ a x y : K, v (y - a) ≤ max (v (y - x)) (v (x - a)) := by
    intro a x y
    have : y - a = (y - x) + (x - a) := by ring
    rw [this]
    exact Valuation.map_add v _ _
  obtain ⟨γ, hγ⟩ : ∃ γ : Γ₀ˣ, γ < 1 := by
    obtain ⟨g, hg⟩ := exists_ne (1 : Γ₀ˣ)
    rcases lt_or_gt_of_ne hg with h | h
    · exact ⟨g, h⟩
    · exact ⟨g⁻¹, inv_lt_one'.2 h⟩
  apply le_antisymm
  · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro U ⟨a, r, rfl⟩
    rw [Set.mem_setOf_eq, @isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨{y | v (y - x) < (r : Γ₀)}, ?_, TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, r, rfl⟩, ?_⟩
    · intro y hy
      exact (tri a x y).trans (max_le hy.le hx)
    · show v (x - x) < (r : Γ₀)
      rw [sub_self, Valuation.map_zero]
      exact Units.zero_lt r
  · rw [TopologicalSpace.le_generateFrom_iff_subset_isOpen]
    rintro U ⟨a, r, rfl⟩
    rw [Set.mem_setOf_eq, @isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      refine ⟨{y | v (y - x) ≤ ((r * γ : Γ₀ˣ) : Γ₀)}, ?_,
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, r * γ, rfl⟩, ?_⟩
      · intro y hy
        refine lt_of_le_of_lt hy ?_
        rw [Units.val_mul]
        have h1 : ((γ : Γ₀ˣ) : Γ₀) < 1 := by exact_mod_cast hγ
        calc (r : Γ₀) * γ < r * 1 := mul_lt_mul_of_pos_left h1 (Units.zero_lt r)
          _ = r := mul_one _
      · show v (x - x) ≤ _
        rw [sub_self, Valuation.map_zero]
        exact zero_le'
    · have hne : v (x - a) ≠ 0 := by
        rw [Ne, Valuation.zero_iff]
        exact sub_ne_zero.2 hxa
      refine ⟨{y | v (y - x) ≤ ((Units.mk0 _ hne : Γ₀ˣ) : Γ₀)}, ?_,
        TopologicalSpace.isOpen_generateFrom_of_mem ⟨x, Units.mk0 _ hne, rfl⟩, ?_⟩
      · intro y hy
        simp only [Set.mem_setOf_eq, Units.val_mk0] at hy ⊢
        exact lt_of_le_of_lt ((tri a x y).trans (max_le hy le_rfl)) hx
      · show v (x - x) ≤ _
        rw [sub_self, Valuation.map_zero]
        exact zero_le'
