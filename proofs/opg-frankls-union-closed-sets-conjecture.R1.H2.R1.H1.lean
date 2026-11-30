import OMAReductions.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1

-- Credit: @Oceanswave
/-!
# Frankl's conjecture for union- and intersection-closed families of finite sets

Proves `opg-frankls-union-closed-sets-conjecture.R1.H2.R1.H1`: pick a nonempty `M ∈ F` of
minimum cardinality and an element `x ∈ M`. Every `A ∈ F` with `x ∉ A` satisfies `A ∩ M = ∅`
(otherwise `A ∩ M ∈ F` is nonempty with strictly smaller cardinality than `M`), so `A ↦ A ∪ M`
injects `{A ∈ F | x ∉ A}` into `{A ∈ F | x ∈ A}`.
-/

theorem OMA.solution : OMA.R_opg_frankls_union_closed_sets_conjecture_R1_H2_R1.H1 := by
  intro α _ F ⟨A₀, hA₀F, hA₀ne⟩ hU _ hI
  let G : Finset (Finset α) := F.filter fun A ↦ 0 < A.card
  have hGne : G.Nonempty := ⟨A₀, Finset.mem_filter.mpr ⟨hA₀F, Finset.card_pos.mpr hA₀ne⟩⟩
  obtain ⟨M, hMG, hMmin⟩ := Finset.exists_min_image G Finset.card hGne
  obtain ⟨hMF, hMpos⟩ := Finset.mem_filter.mp hMG
  obtain ⟨x, hxM⟩ := Finset.card_pos.mp hMpos
  have hdisj : ∀ A ∈ F, x ∉ A → A ∩ M = ∅ := by
    intro A hAF hxA
    by_contra hne
    have hpos : 0 < (A ∩ M).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
    have hss : A ∩ M ⊂ M :=
      (Finset.ssubset_iff_of_subset fun y hy ↦ (Finset.mem_inter.mp hy).2).mpr
        ⟨x, hxM, fun h ↦ hxA (Finset.mem_inter.mp h).1⟩
    have hlt := Finset.card_lt_card hss
    have hle := hMmin (A ∩ M) (Finset.mem_filter.mpr ⟨hI A hAF M hMF, hpos⟩)
    omega
  have hle : (F.filter fun A ↦ ¬ x ∈ A).card ≤ (F.filter fun A ↦ x ∈ A).card := by
    refine Finset.card_le_card_of_injOn (fun A ↦ A ∪ M) ?_ ?_
    · intro A hA
      obtain ⟨hAF, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨hU A hAF M hMF, Finset.mem_union_right A hxM⟩)
    · intro A hA B hB hEq
      obtain ⟨hAF, hxA⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hA)
      obtain ⟨hBF, hxB⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hB)
      have hAM := hdisj A hAF hxA
      have hBM := hdisj B hBF hxB
      ext y
      have h1 := Finset.ext_iff.mp hEq y
      have h2 := Finset.ext_iff.mp hAM y
      have h3 := Finset.ext_iff.mp hBM y
      rw [Finset.mem_union, Finset.mem_union] at h1
      rw [Finset.mem_inter] at h2 h3
      have hne := Finset.notMem_empty y
      tauto
  have hsum := Finset.card_filter_add_card_filter_not (s := F) (fun A ↦ x ∈ A)
  exact ⟨x, by omega⟩
