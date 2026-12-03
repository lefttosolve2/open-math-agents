import OMAStatements.S_arxiv_2109_09215

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09215.main := by
  intro L _ _ ⟨a, b, c, h⟩
  by_contra hcon
  have hp : ∀ p : L, SupIrred p → SupPrime p := by
    intro p hp
    by_contra hnp
    exact hcon ⟨p, hp, hnp⟩
  apply h
  haveI := Fintype.ofFinite L
  haveI : Nonempty L := ⟨a⟩
  letI := Fintype.toOrderBot L
  refine le_antisymm ?_ (le_inf (sup_le inf_le_left inf_le_left)
    (sup_le_sup inf_le_right inf_le_right))
  obtain ⟨s, hs, hirr⟩ := exists_supIrred_decomposition (a ⊓ (b ⊔ c))
  rw [← hs]
  refine Finset.sup_le (fun p hps => ?_)
  have hle : p ≤ a ⊓ (b ⊔ c) := hs ▸ Finset.le_sup (f := id) hps
  have hpa : p ≤ a := hle.trans inf_le_left
  rcases (hp p (hirr hps)).le_sup.1 (hle.trans inf_le_right) with h1 | h1
  · exact le_sup_of_le_left (le_inf hpa h1)
  · exact le_sup_of_le_right (le_inf hpa h1)
