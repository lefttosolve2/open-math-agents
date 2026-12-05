import OMAStatements.S_mo_96275

-- Proof against a statement another account has sent (pull request 143961); not merged yet.
-- The range V of i is A-invariant, so its orthogonal complement is too (A symmetric). An eigenvector
-- of A splits as v + w with v in V, w in the complement, both eigenvectors for the same value;
-- a nonzero w is covered by the hypothesis, and a nonzero v pulls back to an eigenvector of B.

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by
  intro E _ _ _ F _ _ A B i hA hi hAB r hr hmin
  have hAi : ∀ y, A (i y) = i (B y) := fun y => LinearMap.congr_fun hAB y
  have hVinv : ∀ v ∈ LinearMap.range i, A v ∈ LinearMap.range i := by
    rintro v ⟨y, rfl⟩
    exact ⟨B y, (hAi y).symm⟩
  have hWinv : ∀ w ∈ (LinearMap.range i)ᗮ, A w ∈ (LinearMap.range i)ᗮ := by
    intro w hw
    rw [Submodule.mem_orthogonal] at hw ⊢
    intro u hu
    rw [← hA u w]
    exact hw _ (hVinv u hu)
  constructor
  · rintro ⟨_, hmin'⟩ s x _ hx0 hx
    exact hmin' s ⟨x, hx0, hx⟩
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy0, hy⟩ := hr
      refine ⟨i y, ?_, ?_⟩
      · intro h0
        apply hy0
        apply hi
        rw [h0, map_zero]
      · rw [hAi, hy, map_smul]
    · rintro s ⟨x, hx0, hx⟩
      obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.range i) x
      rw [map_add, smul_add] at hx
      have heq : A v - s • v = s • w - A w := by
        rw [sub_eq_sub_iff_add_eq_add]
        rw [hx]
        abel
      have hm1 : A v - s • v ∈ LinearMap.range i :=
        Submodule.sub_mem _ (hVinv v hv) (Submodule.smul_mem _ s hv)
      have hm2 : s • w - A w ∈ (LinearMap.range i)ᗮ :=
        Submodule.sub_mem _ (Submodule.smul_mem _ s hw) (hWinv w hw)
      have hz : A v - s • v = 0 := by
        have hmem : A v - s • v ∈ LinearMap.range i ⊓ (LinearMap.range i)ᗮ :=
          ⟨hm1, heq ▸ hm2⟩
        rw [Submodule.inf_orthogonal_eq_bot] at hmem
        exact (Submodule.mem_bot ℝ).mp hmem
      have hAv : A v = s • v := sub_eq_zero.mp hz
      have hAw : A w = s • w := by
        have : s • w - A w = 0 := by rw [← heq]; exact hz
        exact (sub_eq_zero.mp this).symm
      by_cases hw0 : w = 0
      · subst hw0
        rw [add_zero] at hx0
        obtain ⟨y, rfl⟩ := hv
        apply hmin s
        refine ⟨y, ?_, ?_⟩
        · intro h0
          apply hx0
          rw [h0, map_zero]
        · apply hi
          rw [← hAi, hAv, map_smul]
      · exact h s w hw hw0 hAw
