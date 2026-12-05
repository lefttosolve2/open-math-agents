import OMAStatements.S_mo_96275

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by
  intro E _ _ _ F _ _ A B i hA hi hcomm r hr hmin
  have hAi : ∀ f, A (i f) = i (B f) := fun f => by
    have := congrArg (fun g => g f) hcomm; simpa using this
  constructor
  · rintro ⟨-, h⟩ s x _ hx hAx
    exact h s ⟨x, hx, hAx⟩
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy, hBy⟩ := hr
      refine ⟨i y, ?_, ?_⟩
      · intro h0; exact hy (hi (by simpa using h0))
      · rw [hAi, hBy, map_smul]
    · rintro s ⟨x, hx, hAx⟩
      set W := LinearMap.range i
      obtain ⟨w, hw, w', hw', rfl⟩ := W.exists_add_mem_mem_orthogonal x
      have hAw : A w ∈ W := by
        obtain ⟨f, rfl⟩ := hw; exact ⟨B f, (hAi f).symm⟩
      have hAw' : A w' ∈ Wᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [← hA]
        have : A u ∈ W := by
          obtain ⟨f, rfl⟩ := hu; exact ⟨B f, (hAi f).symm⟩
        exact Submodule.inner_right_of_mem_orthogonal this hw'
      have h1 : A w - s • w ∈ W := W.sub_mem hAw (W.smul_mem s hw)
      have h2 : A w' - s • w' ∈ Wᗮ := Wᗮ.sub_mem hAw' (Wᗮ.smul_mem s hw')
      have heq : A w - s • w = -(A w' - s • w') := by
        rw [map_add, smul_add] at hAx
        rw [eq_neg_iff_add_eq_zero]
        calc A w - s • w + (A w' - s • w') = (A w + A w') - (s • w + s • w') := by abel
          _ = 0 := by rw [hAx, sub_self]
      have h0 : A w - s • w = 0 := by
        have hm : A w - s • w ∈ W ⊓ Wᗮ := ⟨h1, by rw [heq]; exact Wᗮ.neg_mem h2⟩
        rw [Submodule.inf_orthogonal_eq_bot] at hm
        simpa using hm
      have h0' : A w' - s • w' = 0 := by
        rw [h0] at heq; exact neg_eq_zero.mp heq.symm
      by_cases hw'0 : w' = 0
      · subst hw'0
        have hw0 : w ≠ 0 := by simpa using hx
        obtain ⟨f, rfl⟩ := hw
        apply hmin
        refine ⟨f, ?_, ?_⟩
        · rintro rfl; exact hw0 (map_zero i)
        · apply hi
          rw [← hAi, map_smul]; exact sub_eq_zero.mp h0
      · exact h s w' hw' hw'0 (sub_eq_zero.mp h0')
