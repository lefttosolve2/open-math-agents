import OMAStatements.S_mo_348817
open Set OMA.S_mo_348817
private theorem witness {X : Type*} [TopologicalSpace X] (A : Set X) : IsCompact A ↔ FiniteWitness {s : Set X | IsClosed s} A := by
  classical
  rw [isCompact_iff_finite_subfamily_closed]
  constructor
  · intro h D hD he
    obtain ⟨u, hu⟩ := h (fun i : D => i.val) (fun i => hD i.property) (sInter_eq_iInter ▸ he)
    refine ⟨u.image Subtype.val, ?_, ?_⟩
    · rw [Finset.coe_image]
      rintro _ ⟨i, _, rfl⟩
      exact i.property
    · rwa [Finset.coe_image, sInter_image]
  · intro h ι f hf he
    obtain ⟨u, hu, he'⟩ := h (range f) (by rintro _ ⟨i,rfl⟩; exact hf i) (by rwa [sInter_range])
    let g (i : ↥u) := rangeSplitting f ⟨i.val, hu i.property⟩
    refine ⟨u.attach.image g, ?_⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    apply eq_empty_iff_forall_notMem.mp he' x
    refine ⟨hx.1, ?_⟩
    intro s hs
    let i : ↥u := ⟨s, hs⟩
    have hi : g i ∈ u.attach.image g := Finset.mem_image.mpr ⟨i, Finset.mem_attach _ _, rfl⟩
    have hh := mem_iInter₂.mp hx.2 (g i) hi
    simpa [g, apply_rangeSplitting, i] using hh

private theorem all_comp {X : Type*} [TopologicalSpace X] (hc : IsCompact (univ : Set X)) (h : ∀ A : Set X, IsCompact A → A.Finite ∨ A = univ) (A : Set X) : IsCompact A := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact isCompact_empty
  apply isCompact_iff_finite_subcover.mpr
  intro ι U ho hcov
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
  have hf : (U i)ᶜ.Finite := (h _ (hc.of_isClosed_subset (ho i).isClosed_compl (subset_univ _))).resolve_right (by intro e; have hh : x ∈ (U i)ᶜ := e ▸ mem_univ _; exact hh hi)
  have hfin : (A ∩ (U i)ᶜ).Finite := hf.subset inter_subset_right
  obtain ⟨v,hv⟩ := hfin.isCompact.elim_finite_subcover U ho (inter_subset_left.trans hcov)
  refine ⟨insert i v, ?_⟩
  intro y hy
  by_cases hyi : y ∈ U i
  · exact mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self _ _, hyi⟩
  · obtain ⟨j,hj,hyj⟩ := mem_iUnion₂.mp (hv ⟨hy,hyi⟩)
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem hj,hyj⟩

private def optTop {X : Type*} [TopologicalSpace X] : TopologicalSpace (Option X) where
  IsOpen s := IsOpen (Option.some ⁻¹' s) ∧ (none ∈ s → s = univ)
  isOpen_univ := by simp
  isOpen_inter s t hs ht := ⟨hs.1.inter ht.1, by intro h; rw [hs.2 h.1,ht.2 h.2, inter_self]⟩
  isOpen_sUnion S h := by
    constructor
    · rw [preimage_sUnion]; exact isOpen_biUnion (fun s hs => (h s hs).1)
    · rintro ⟨s,hs,hn⟩; apply eq_univ_of_univ_subset; rw [← (h s hs).2 hn]; exact subset_sUnion_of_mem hs

theorem OMA.solution : type_of% @OMA.S_mo_348817.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X K hK
    constructor
    · rintro ⟨t,ht⟩
      letI := t
      refine ⟨{s | IsClosed s}, ?_, ⟨isClosed_empty,isClosed_univ,fun U hU V hV => IsClosed.union hU hV, fun D hD => isClosed_sInter (fun s hs => hD hs)⟩, ?_⟩
      · intro s hs
        exact (ht s).mp (((ht univ).mpr hK).of_isClosed_subset hs (subset_univ s))
      · intro A; exact (ht A).symm.trans (witness A)
    · rintro ⟨C,_,hc,h⟩
      letI t := TopologicalSpace.ofClosed C hc.1 hc.2.2.2 hc.2.2.1
      have e : {s : Set X | IsClosed s} = C := by
        ext s
        change IsClosed s ↔ s ∈ C
        rw [← isOpen_compl_iff]
        change sᶜᶜ ∈ C ↔ _
        rw [compl_compl]
      refine ⟨t, fun A => ?_⟩
      rw [witness, e, ← h]
  · intro X t hc h A
    exact @all_comp X t hc h A
  · rintro ⟨t, h⟩
    letI := t
    have hh := (h (range Nat.succ)).mp (all_comp ((h univ).mpr (Or.inr rfl)) (fun A => (h A).mp) _)
    rcases hh with hf | he
    · exact (infinite_range_of_injective Nat.succ_injective) hf
    · have : 0 ∈ range Nat.succ := he ▸ mem_univ _
      simpa using this
  · intro X t
    letI := t
    letI t' : TopologicalSpace (Option X) := optTop
    refine ⟨t', fun A => ?_⟩
    by_cases hn : none ∈ A
    · simp only [hn, true_or, iff_true]
      apply isCompact_iff_finite_subcover.mpr
      intro ι U ho hc
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hn)
      refine ⟨{i}, ?_⟩
      simpa [(ho i).2 hi] using (subset_univ A)
    · simp only [hn, false_or]
      have ind : Topology.IsInducing (@Option.some X) := by
        constructor
        apply TopologicalSpace.ext
        funext s
        apply propext
        change IsOpen s ↔ ∃ v, @IsOpen _ t' v ∧ Option.some ⁻¹' v = s
        constructor
        · intro hs
          have eq := preimage_image_eq s (Option.some_injective X)
          refine ⟨Option.some '' s, ⟨eq.symm ▸ hs, ?_⟩, eq⟩
          rintro ⟨x,_,hx⟩; cases hx
        · rintro ⟨v,hv,rfl⟩; exact hv.1
      have e : Option.some '' (Option.some ⁻¹' A) = A := by
        ext x; cases x with
        | none => simp [hn]
        | some x => simp
      simpa [e] using (ind.isCompact_iff (s := Option.some ⁻¹' A)).symm
