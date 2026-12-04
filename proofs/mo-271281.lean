import OMAStatements.S_mo_271281

namespace OMA.P_mo_271281

open OMA.S_mo_271281 Set TopologicalSpace Topology

theorem solution : type_of% @OMA.S_mo_271281.main := by
  intro A B _ _ _ f hf
  constructor
  · intro _
    exact NoetherianSpace.isCompact Set.univ
  · intro hcomp
    -- Around each x : A, f gives an open partial homeomorphism e x with x ∈ (e x).source
    have hex : ∀ x : A, ∃ U : Set A, IsOpen U ∧ x ∈ U ∧ NoetherianSpace U := by
      intro x
      obtain ⟨e, hxe, _⟩ := hf x
      refine ⟨e.source, e.open_source, hxe, ?_⟩
      have htarget_noeth : NoetherianSpace e.target := inferInstance
      let φ : e.target → e.source := fun y => ⟨e.symm y.1, e.map_target y.2⟩
      have hφ_cont : Continuous φ :=
        (e.continuousOn_symm.comp_continuous continuous_subtype_val fun y => y.2).subtype_mk _
      have hφ_surj : Function.Surjective φ := fun ⟨a, ha⟩ =>
        ⟨⟨e a, e.map_source ha⟩, Subtype.ext (e.left_inv ha)⟩
      exact noetherianSpace_of_surjective φ hφ_cont hφ_surj
    choose U hU_open hU_mem hU_noeth using hex
    obtain ⟨F, hF_cov⟩ := hcomp.elim_finite_subcover U hU_open
      (fun x _ => Set.mem_iUnion.mpr ⟨x, hU_mem x⟩)
    have huniv : (Set.univ : Set A) = ⋃ x : F, U x.1 := by
      ext a
      simp only [Set.mem_univ, Set.mem_iUnion, Subtype.exists, true_iff]
      have ha := hF_cov (Set.mem_univ a)
      simpa only [Set.mem_iUnion] using ha
    rw [← noetherian_univ_iff, huniv]
    let _ : ∀ x : F, NoetherianSpace (U x.1) := fun x => hU_noeth x.1
    exact NoetherianSpace.iUnion fun x : F => U x.1

end OMA.P_mo_271281

theorem OMA.solution : type_of% @OMA.S_mo_271281.main :=
  OMA.P_mo_271281.solution
