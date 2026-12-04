import OMAStatements.S_arxiv_1807_07929

import Mathlib
open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1807_07929.main := by
  classical
  intro G _ _ _ _ _ Γ _ _ u
  let q : G → G ⧸ Γ := (↑)
  choose K hK hn using (fun g : G => exists_compact_mem_nhds g)
  have cover : (univ : Set (G ⧸ Γ)) ⊆ ⋃ g : G,q '' interior (K g) := by
    rintro y _
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective y
    exact mem_iUnion.mpr ⟨g,g,mem_interior_iff_mem_nhds.mpr (hn g),rfl⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun g => q '' interior (K g))
    (fun g => QuotientGroup.isOpenMap_coe _ isOpen_interior) cover
  let D := ⋃ g ∈ s,K g
  have compact : IsCompact D := s.finite_toSet.isCompact_biUnion fun g _ => hK g
  have reps (g : G) : ∃ k : D, ∃ v : Γ,g=(k:G)*(v:G) := by
    obtain ⟨a,ha⟩ := mem_iUnion.mp (hs (mem_univ (q g)))
    obtain ⟨has,t,ht,he⟩ := mem_iUnion.mp ha
    have htg : t⁻¹*g∈Γ := QuotientGroup.eq.mp he
    exact ⟨⟨t,mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨has,interior_subset ht⟩⟩⟩,⟨t⁻¹*g,htg⟩,by simp⟩
  let C := ((↑) : Γ → G) '' conjugatesOf u
  have hC : IsClosed C := (Subgroup.isClosed_of_discrete (H := Γ)).isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete _)
  letI : CompactSpace D := isCompact_iff_compactSpace.mp compact
  let T := {z : D × G | (z.1:G)⁻¹*z.2*(z.1:G) ∈ C}
  have hT : IsClosed T := hC.preimage (show Continuous (fun z : D × G => (z.1:G)⁻¹*z.2*(z.1:G)) by fun_prop)
  have eq : conjugatesOf (u:G) = Prod.snd '' T := by
    ext z
    constructor
    · intro hz
      obtain ⟨g,rfl⟩ := isConj_iff.mp hz
      obtain ⟨k,v,he⟩ := reps g
      refine ⟨(k,g*u*g⁻¹),?_,rfl⟩
      refine ⟨v*u*v⁻¹,isConj_iff.mpr ⟨v,rfl⟩,?_⟩
      push_cast; rw [he]; group
    · rintro ⟨⟨k,w⟩,⟨a,ha,he⟩,rfl⟩
      obtain ⟨v,rfl⟩ := isConj_iff.mp ha
      apply isConj_iff.mpr
      refine ⟨(k:G)*(v:G),?_⟩
      change ↑(v*u*v⁻¹)=(k:G)⁻¹*w*(k:G) at he
      calc
        _ = (k:G)*↑(v*u*v⁻¹)*(k:G)⁻¹ := by push_cast; group
        _ = w := by rw [he]; group
  rw [eq]
  exact isClosedMap_snd_of_compactSpace _ hT
