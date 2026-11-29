import OMAReductions.R_mo_490051_R1

-- Step mo-490051.R1.H1: hypothesis H1 of reduction mo-490051.R1
-- Credit: @rubencampanacho

theorem OMA.solution : OMA.R_mo_490051_R1.H1 := by
  intro n F _ _ hunion ⟨B, hBF, k, hkB, hdisj⟩
  refine ⟨k, ?_⟩
  let S₀ := F.filter (fun A => k ∉ A)
  let S₁ := F.filter (fun A => k ∈ A)
  have hBcard : 1 ≤ B.card := Finset.one_le_card.mpr ⟨k, hkB⟩
  have hmap : ∀ A ∈ S₀, A ∪ B ∈ S₁ := by
    intro A hA
    obtain ⟨hAF, _⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨hunion A hAF B hBF, Finset.mem_union_right A hkB⟩
  have hinj : Set.InjOn (fun A => A ∪ B) (S₀ : Set (Finset (Fin n))) := by
    intro A₁ hA₁ A₂ hA₂ heq
    have hd₁ : Disjoint A₁ B := hdisj A₁ (Finset.mem_filter.mp hA₁).1 (Finset.mem_filter.mp hA₁).2
    have hd₂ : Disjoint A₂ B := hdisj A₂ (Finset.mem_filter.mp hA₂).1 (Finset.mem_filter.mp hA₂).2
    calc A₁ = (A₁ ∪ B) \ B := (Finset.union_sdiff_cancel_right hd₁).symm
      _ = (A₂ ∪ B) \ B := by dsimp only at heq; rw [heq]
      _ = A₂ := Finset.union_sdiff_cancel_right hd₂
  have hsub : S₀.image (fun A => A ∪ B) ⊆ S₁ := by
    intro C hC
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
    exact hmap A hA
  calc ∑ A ∈ S₀, (A.card + 1)
      ≤ ∑ A ∈ S₀, (A ∪ B).card := by
        apply Finset.sum_le_sum
        intro A hA
        have hd : Disjoint A B := hdisj A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2
        rw [Finset.card_union_of_disjoint hd]
        omega
    _ = ∑ C ∈ S₀.image (fun A => A ∪ B), C.card :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ C ∈ S₁, C.card :=
        Finset.sum_le_sum_of_subset hsub
