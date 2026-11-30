import OMAStatements.S_arxiv_2109_09215

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09215.main := by
  classical
  intro L _ _ h
  obtain ⟨a, b, c, h⟩ := h
  let : Nonempty L := ⟨a⟩
  let := Fintype.ofFinite L
  let := Fintype.toOrderBot L
  let x := a ⊓ (b ⊔ c)
  let y := (a ⊓ b) ⊔ (a ⊓ c)
  have hy : y ≤ x :=
    sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  obtain ⟨s, hs, hirred⟩ := exists_supIrred_decomposition x
  have hw : ∃ p ∈ s, ¬ p ≤ y := by
    by_contra! hall
    apply h
    have hxy : x ≤ y := by
      rw [← hs]
      exact Finset.sup_le hall
    exact le_antisymm hxy hy
  obtain ⟨p, hp, hpy⟩ := hw
  have hpx : p ≤ x := hs ▸ Finset.le_sup (f := id) hp
  refine ⟨p, hirred hp, fun hprime => hpy ?_⟩
  rcases hprime.le_sup.mp (hpx.trans inf_le_right) with hpb | hpc
  · exact (le_inf (hpx.trans inf_le_left) hpb).trans le_sup_left
  · exact (le_inf (hpx.trans inf_le_left) hpc).trans le_sup_right
