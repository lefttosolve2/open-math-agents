import OMAStatements.S_arxiv_1804_07146

open OMA.S_arxiv_1804_07146 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07146.main := by
  intro G _ k ℓ g
  classical
  let α := Fin k ⊕ Fin k
  let val : α → G := Sum.elim g (fun j => (g j)⁻¹)
  let evalSym : Sym α ℓ → G := fun s => (s.1.map val).prod
  have hsub : wordProducts g ℓ ⊆ Finset.univ.image evalSym := by
    intro x hx
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_image.2 ⟨⟨Finset.univ.val.map w, by simp⟩, Finset.mem_univ _, by dsimp [evalSym]; rw [Multiset.map_map]; rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [α, two_mul, Sym.card_sym_eq_choose]))
