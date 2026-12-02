import OMAStatements.S_mo_365064

theorem OMA.solution : type_of% @OMA.S_mo_365064.main := by
  classical
  intro X Y _ _ adj w wY _ hw hadj hrow hcol hwY
  let t : X → Finset Y := fun x => Finset.univ.filter (fun y => adj x y)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 (by
    intro s
    have key : (s.card : ℝ) ≤ (s.biUnion t).card := by
      calc (s.card : ℝ) = ∑ x ∈ s, ∑ y, w x y := by simp [hrow]
        _ = ∑ x ∈ s, ∑ y ∈ s.biUnion t, w x y := by
          apply Finset.sum_congr rfl
          intro x hx
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro y _ hy
          apply hadj
          intro ha
          apply hy
          exact Finset.mem_biUnion.2 ⟨x, hx, by simp [t, ha]⟩
        _ = ∑ y ∈ s.biUnion t, ∑ x ∈ s, w x y := Finset.sum_comm
        _ ≤ ∑ y ∈ s.biUnion t, ∑ x, w x y :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ _) (fun x _ _ => hw x y)
        _ = (s.biUnion t).card * wY := by simp [hcol]
        _ ≤ (s.biUnion t).card := by
          have := mul_le_mul_of_nonneg_left hwY (Nat.cast_nonneg (α := ℝ) (s.biUnion t).card)
          linarith
    exact_mod_cast key)
  exact ⟨f, hf, fun x => by simpa [t] using hft x⟩
