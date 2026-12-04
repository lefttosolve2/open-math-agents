import OMAStatements.S_mo_38221
open OMA.S_mo_38221 in
theorem OMA.solution : type_of% @OMA.S_mo_38221.main := by
  intro n p r
  have hset : boundary n (ball n p) r = ball n (p + r) \ ball n p := by
    ext x
    simp only [boundary, ball, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      not_le]
    constructor
    · rintro ⟨h1, y, hy, hd⟩
      constructor
      · have hsub : x ⊆ y ∪ symmDiff x y := by
          intro a ha
          by_cases hay : a ∈ y
          · exact Finset.mem_union_left _ hay
          · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨ha, hay⟩))
        have h2 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        unfold OMA.S_mo_38221.dist at hd
        omega
      · by_contra hcon
        have hx : x.card ≤ p := not_lt.mp hcon
        have := h1 x hx
        simp [OMA.S_mo_38221.dist] at this
    · rintro ⟨h1, h2⟩
      constructor
      · intro y hy
        unfold OMA.S_mo_38221.dist
        rw [Finset.card_pos]
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hxy : x = y := symmDiff_eq_bot.mp hne
        rw [hxy] at h2
        omega
      · obtain ⟨y, hyx, hyc⟩ := Finset.exists_subset_card_eq (show p ≤ x.card by omega)
        refine ⟨y, by omega, ?_⟩
        unfold OMA.S_mo_38221.dist
        have hsd : symmDiff x y = x \ y := by
          ext a
          simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
          constructor
          · rintro (h | h)
            · exact h
            · exact absurd (hyx h.1) h.2
          · intro h; exact Or.inl h
        rw [hsd, Finset.card_sdiff_of_subset hyx]
        omega
  refine ⟨hset, ?_⟩
  rw [hset]
  have hfib := Finset.card_eq_sum_card_fiberwise (s := ball n (p + r) \ ball n p)
    (t := Finset.Ioc p (p + r)) (f := fun x : Finset (Fin n) => x.card) (by
      intro x hx
      have hx' : x ∈ ball n (p + r) \ ball n p := Finset.mem_coe.mp hx
      simp only [ball, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        not_le] at hx'
      exact Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨hx'.2, hx'.1⟩))
  rw [hfib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := Finset.mem_Ioc.mp hi
  have e : (ball n (p + r) \ ball n p).filter (fun x : Finset (Fin n) => x.card = i) =
      Finset.powersetCard i (Finset.univ : Finset (Fin n)) := by
    ext x
    simp only [ball, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, not_le,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨⟨by omega, by omega⟩, h⟩
  rw [e, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
