import OMAReductions.R_mo_453558_R2

-- Credit: @bigdegenenergy

 theorem OMA.solution : OMA.R_mo_453558_R2.H1 := by
  classical
  intro V _ G _ hnear S hS u v p hp
  obtain ⟨a, b, q, hq, hsize⟩ := hnear
  have hmax : q.length ≤ p.length := hp.2 a b q hq
  by_contra hmiss
  let T := p.support.toFinset
  have hT : T.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hp.1.support_nodup, p.length_support]
  have hsub : S ⊆ Finset.univ \ T := by
    intro x hx
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, ?_⟩
    intro hxt
    exact hmiss ⟨x, hx, List.mem_toFinset.mp hxt⟩
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, hT, hS] at hcount
  by_cases h : 3 ≤ Fintype.card V
  · rw [min_eq_left h] at hcount
    omega
  · rw [min_eq_right (by omega : Fintype.card V ≤ 3)] at hcount
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
