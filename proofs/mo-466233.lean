import OMAStatements.S_mo_466233

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_466233.main := by
  classical
  intro V ι _ _ _ _ _ _ W X hW hX e
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let A : Set X := Subtype.val ⁻¹' (W : Set V)
  have hA : IsClosed A := hW.preimage continuous_subtype_val
  let inc : A → W := fun x => ⟨x.val.val, x.property⟩
  have hc : Continuous inc :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have ext (j : ι) : ∃ g : C(X, ℝ), ∀ x : A, g x = e (inc x) j := by
    let f : C(A, ℝ) :=
      ⟨fun x => e (inc x) j, (continuous_apply j).comp (e.continuous.comp hc)⟩
    obtain ⟨g, hg⟩ := f.exists_extension' hA.isClosedEmbedding_subtypeVal
    exact ⟨g, congrFun hg⟩
  choose g hg using ext
  let G : C(X, ι → ℝ) := ⟨fun x j => g j x, continuous_pi fun j => (g j).continuous⟩
  refine ⟨⟨e.symm ∘ G, e.symm.continuous.comp G.continuous⟩, fun x hx => ?_⟩
  apply e.injective
  change e (e.symm (G x)) = e ⟨x, hx⟩
  rw [e.apply_symm_apply]
  funext j
  exact hg j ⟨x, hx⟩
