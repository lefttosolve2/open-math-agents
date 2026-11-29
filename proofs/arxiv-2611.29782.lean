import OMAStatements.S_arxiv_2611_29782

open OMA.S_arxiv_2611_29782

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_29782.main := by
  classical
  intro K _ A hA hanti F hF hle
  let S : Finset Permutation := F.biUnion Finsupp.support
  have hex : ∀ p ∈ S, ∃ a ∈ A, occurs a p := fun p hp => by
    rcases Finset.mem_biUnion.mp hp with ⟨f, hfF, hpf⟩; exact (Finsupp.mem_supported K f).mp (hF f hfF) (Finset.mem_coe.mpr hpf)
  let B : Finset Permutation := S.attach.image fun p => Classical.choose (hex p.1 p.2)
  obtain ⟨q, hqA, hqB⟩ := hA.exists_notMem_finite B.finite_toSet
  have hq_mem : Finsupp.single q (1 : K) ∈ monomialIdeal K A := (Finsupp.mem_supported K _).mpr fun x hx => by
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset (Finset.mem_coe.mp hx))]; exact ⟨q, hqA, OrderEmbedding.id _, fun _ _ => Iff.rfl⟩
  have hq_sup : q ∈ (Finsupp.single q (1 : K)).support := Finsupp.mem_support_iff.mpr (by rw [Finsupp.single_eq_same]; exact one_ne_zero)
  rcases (Finsupp.mem_supported K _).mp (hle hq_mem) (Finset.mem_coe.mpr hq_sup) with ⟨p, ⟨f, hfF, hpf⟩, g, hg⟩
  have hpS : p ∈ S := Finset.mem_biUnion.mpr ⟨f, hfF, hpf⟩
  obtain ⟨haA, h, hh⟩ := Classical.choose_spec (hex p hpS)
  have haq : Classical.choose (hex p hpS) ≠ q := fun heq => hqB (Finset.mem_coe.mpr (heq ▸ Finset.mem_image.mpr ⟨⟨p, hpS⟩, Finset.mem_attach _ _, rfl⟩))
  exact hanti haA hqA haq ⟨h.comp g, fun i j => (hh i j).trans (hg (h i) (h j))⟩
