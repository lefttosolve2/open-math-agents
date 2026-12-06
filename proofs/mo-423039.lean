import OMAStatements.S_mo_423039

open Set

theorem OMA.solution : type_of% @OMA.S_mo_423039.main := by
  intro O A Q _ _ _ _ _ s t q ht hprop hq_open hq_surj hq_iff
  have hcover : ∀ x : O, ∃ V N : Set O, IsOpen V ∧ x ∈ V ∧ V ⊆ N ∧ IsCompact N := by
    intro x
    obtain ⟨N, hN_comp, hN_nhds⟩ := exists_compact_mem_nhds x
    obtain ⟨V, hVN, hV_open, hxV⟩ := mem_nhds_iff.mp hN_nhds
    exact ⟨V, N, hV_open, hxV, hVN, hN_comp⟩
  choose V N hV_open hxV hVN hN_comp using hcover
  obtain ⟨F, hF⟩ :=
    isCompact_univ.elim_finite_subcover (fun x : O => q '' V x)
      (fun x => hq_open (V x) (hV_open x))
      (fun y _ => by
        obtain ⟨x, rfl⟩ := hq_surj y
        exact mem_iUnion.mpr ⟨x, ⟨x, hxV x, rfl⟩⟩)
  let K : Set O := ⋃ x ∈ F, N x
  have hK_comp : IsCompact K := F.isCompact_biUnion fun x _ => hN_comp x
  have hAK_comp : IsCompact {a : A | s a ∈ K ∧ t a ∈ K} :=
    hprop.isCompact_preimage (hK_comp.prod hK_comp)
  refine ⟨K, hK_comp, hAK_comp, ?_⟩
  intro x
  have hqx : q x ∈ ⋃ z ∈ F, q '' V z := hF (mem_univ (q x))
  rcases mem_iUnion₂.mp hqx with ⟨z, hzF, x₀, hx₀V, hqz⟩
  obtain ⟨a₀, ha₀s, ha₀t⟩ := (hq_iff x₀ x).mp hqz
  obtain ⟨e, ha₀e, hte⟩ := ht a₀
  have hs_cont : Continuous s := continuous_fst.comp hprop.continuous
  let W : Set A := e.source ∩ s ⁻¹' V z
  have hW_open : IsOpen W := e.open_source.inter ((hV_open z).preimage hs_cont)
  have ha₀W : a₀ ∈ W := ⟨ha₀e, by simpa [ha₀s] using hx₀V⟩
  let U : Set O := t '' W
  have hU_open : IsOpen U := ht.isOpenMap W hW_open
  have hxU : x ∈ U := ⟨a₀, ha₀W, ha₀t⟩
  have hU_sub_target : U ⊆ e.target := by
    rintro _ ⟨a, haW, rfl⟩
    rw [congrFun hte a]
    exact e.map_source haW.1
  have hsymm_mem : ∀ y ∈ U, s (e.symm y) ∈ K := by
    rintro _ ⟨a, haW, rfl⟩
    rw [congrFun hte a, e.left_inv haW.1]
    exact mem_biUnion hzF (hVN z haW.2)
  let σ : U → {a : A // s a ∈ K} := fun y => ⟨e.symm y.1, hsymm_mem y.1 y.2⟩
  have hσ_cont : Continuous σ :=
    (e.continuousOn_symm.comp_continuous continuous_subtype_val
      fun y => hU_sub_target y.2).subtype_mk _
  refine ⟨U, hU_open, hxU, σ, hσ_cont, ?_⟩
  intro y
  change t (e.symm y.1) = y.1
  rw [congrFun hte (e.symm y.1)]
  exact e.right_inv (hU_sub_target y.2)
