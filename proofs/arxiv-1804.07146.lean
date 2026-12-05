import OMAStatements.S_arxiv_1804_07146
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_07146.main := by
  intro G _ k ℓ g
  classical
  unfold OMA.S_arxiv_1804_07146.wordProducts
  set s : Fin k ⊕ Fin k → G := Sum.elim g (fun j => (g j)⁻¹) with hs
  let F : Sym (Fin k ⊕ Fin k) ℓ → G := fun m => ((m : Multiset (Fin k ⊕ Fin k)).map s).prod
  have hsub : (Finset.univ.image fun w : Fin ℓ → Fin k ⊕ Fin k => ∏ i, s (w i)) ⊆
      (Finset.univ : Finset (Sym (Fin k ⊕ Fin k) ℓ)).image F := by
    intro y hy
    rw [Finset.mem_image] at hy ⊢
    obtain ⟨w, -, rfl⟩ := hy
    refine ⟨⟨Multiset.map w Finset.univ.val, by simp⟩, Finset.mem_univ _, ?_⟩
    show (Multiset.map s (Multiset.map w Finset.univ.val)).prod = _
    rw [Multiset.map_map, Finset.prod_eq_multiset_prod]
    rfl
  calc (Finset.univ.image fun w : Fin ℓ → Fin k ⊕ Fin k => ∏ i, s (w i)).card
      ≤ ((Finset.univ : Finset (Sym (Fin k ⊕ Fin k) ℓ)).image F).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Sym (Fin k ⊕ Fin k) ℓ)).card := Finset.card_image_le
    _ = (2 * k + ℓ - 1).choose ℓ := by
      rw [Finset.card_univ, Sym.card_sym_eq_multichoose, Fintype.card_sum, Fintype.card_fin,
        Nat.multichoose_eq, two_mul]
