import OMAStatements.S_mo_412219
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412219.main := by
  intro G _
  refine ⟨?_, ?_, ?_⟩
  · -- finiteness: `G → G` is finite, hence so is any subgroup of it
    intro h
    haveI := h
    unfold OMA.S_mo_412219.E
    infer_instance
  · -- finite generation: constants on a generating set of `G`, together with the identity map
    intro h
    obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp h
    rw [Group.fg_iff_subgroup_fg, Subgroup.fg_iff]
    let c : G →* (G → G) :=
      { toFun := fun g _ => g, map_one' := rfl, map_mul' := fun _ _ => rfl }
    refine ⟨c '' S ∪ {fun x : G => x}, ?_, (hfin.image _).union (Set.finite_singleton _)⟩
    apply le_antisymm
    · apply Subgroup.closure_mono
      apply Set.union_subset_union_left
      rintro _ ⟨s, _, rfl⟩
      exact ⟨s, rfl⟩
    · unfold OMA.S_mo_412219.E
      rw [Subgroup.closure_le]
      rintro f (⟨g, rfl⟩ | hf)
      · have hmem : c g ∈ Subgroup.map c (Subgroup.closure S) := by
          rw [hS]
          exact ⟨g, Subgroup.mem_top g, rfl⟩
        rw [MonoidHom.map_closure] at hmem
        exact Subgroup.closure_mono Set.subset_union_left hmem
      · exact Subgroup.subset_closure (Or.inr hf)
  · -- residual finiteness: evaluate at a point where the function is not trivial
    intro hG f hf
    have hne : (f : G → G) ≠ 1 := fun h => hf (Subtype.ext h)
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    obtain ⟨N, hN, hfin, hxN⟩ := hG _ hx
    let φ : ↥(OMA.S_mo_412219.E G) →* G :=
      (Pi.evalMonoidHom (fun _ => G) x).comp (OMA.S_mo_412219.E G).subtype
    refine ⟨N.comap φ, hN.comap φ, ⟨?_⟩, ?_⟩
    · rw [Subgroup.index_comap]
      exact fun h => hfin.index_ne_zero (Subgroup.index_eq_zero_of_relIndex_eq_zero h)
    · intro hmem
      exact hxN hmem
