import OMAStatements.S_mo_215792

open Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_215792.main := by
  intro X _ φ N Init hzero hsum hcont hclosed hsub hboundary x hx t ht
  by_contra hbad
  let G := Ici (0 : ℝ) ∩ ⋂ a ∈ Ici (0 : ℝ), {s | φ (min a s) x ∈ N}
  have hGclosed : IsClosed G :=
    isClosed_Ici.inter (isClosed_biInter fun a _ =>
      hclosed.preimage ((hcont x).comp (continuous_const.min continuous_id)))
  have hmem (s : ℝ) : s ∈ G ↔ 0 ≤ s ∧ ∀ a ∈ Icc 0 s, φ a x ∈ N := by
    simp only [G, mem_inter_iff, mem_Ici, mem_iInter, mem_setOf_eq]
    refine and_congr_right fun hs => ⟨?_, ?_⟩
    · intro h a ha
      simpa only [min_eq_left ha.2] using h a ha.1
    · intro h a ha
      exact h _ ⟨le_min ha hs, min_le_right _ _⟩
  have hne : G.Nonempty := ⟨0, (hmem 0).mpr ⟨le_rfl, by
    intro a ha
    have he : a = 0 := le_antisymm ha.2 ha.1
    rw [he, hzero]
    exact hsub hx⟩⟩
  have hbd : BddAbove G := by
    refine ⟨t, fun s hs => ?_⟩
    by_contra! h
    exact hbad ((hmem s).mp hs |>.2 t ⟨ht, h.le⟩)
  let r := sSup G
  have hrG : r ∈ G := hGclosed.csSup_mem hne hbd
  obtain ⟨hr, hbefore⟩ := (hmem r).mp hrG
  have hpoint := hbefore r ⟨hr, le_rfl⟩
  have hshort : ∃ δ > (0 : ℝ), ∀ s ∈ Ico 0 δ, φ (r + s) x ∈ N := by
    by_cases hi : φ r x ∈ interior N
    · have hn : {s | φ s x ∈ N} ∈ 𝓝 r :=
        (hcont x).continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
      obtain ⟨a,b,hab,hball⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
      refine ⟨b-r, by linarith [hab.2], fun s hs => hball ?_⟩
      exact ⟨by linarith [hab.1, hs.1], by linarith [hs.2]⟩
    · have hf : φ r x ∈ frontier N := by
        rw [frontier, hclosed.closure_eq]
        exact ⟨hpoint, hi⟩
      obtain ⟨δ,hδ,hs⟩ := hboundary x hx r hr hf
      refine ⟨δ,hδ, fun s hs' => ?_⟩
      rw [add_comm, hsum]
      exact hs s hs'
  obtain ⟨δ,hδ,hs⟩ := hshort
  have hext : r + δ/2 ∈ G := by
    refine (hmem _).mpr ⟨by linarith, fun a ha => ?_⟩
    rcases le_or_gt a r with h | h
    · exact hbefore a ⟨ha.1,h⟩
    · have ha' : a-r ∈ Ico 0 δ := ⟨by linarith, by linarith [ha.2]⟩
      simpa using hs _ ha'
  have hle : r + δ/2 ≤ r := le_csSup hbd hext
  linarith
