import OMAStatements.S_mo_124610

open Set Topology

theorem OMA.solution : type_of% @OMA.S_mo_124610.main := by
  classical
  intro 𝕜 _ H X _ _ _ _ _ _ _ _ f hf
  let F := ↥(closure (range f))
  let g : H → F := fun x => ⟨f x, subset_closure ⟨x, rfl⟩⟩
  let j : F → X := Subtype.val
  change (∃ d : MetricSpace F, letI := d
    d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      TopologicalSpace.induced j (inferInstance : TopologicalSpace X) ∧ Isometry g) ↔
    IsEmbedding f ∧ IsClosed (range f)
  constructor
  · rintro ⟨d, ht, hi⟩
    have hg : @IsEmbedding H F _ (TopologicalSpace.induced j inferInstance) g := by
      rw [← ht]
      exact hi.isEmbedding
    have hclosed : @IsClosed F (TopologicalSpace.induced j inferInstance) (range g) := by
      rw [← ht]
      exact hi.antilipschitz.isClosed_range hi.uniformContinuous
    have hj : IsClosedEmbedding j := isClosed_closure.isClosedEmbedding_subtypeVal
    refine ⟨hj.isEmbedding.comp hg, ?_⟩
    have himage : j '' range g = range f := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨g x, ⟨x, rfl⟩, rfl⟩
    rw [← himage]
    exact hj.isClosedMap _ hclosed
  · rintro ⟨he, hc⟩
    have hg : Function.Bijective g := by
      refine ⟨fun _ _ h => hf (congrArg j h), ?_⟩
      intro y
      have hy : y.val ∈ range f := closure_minimal (fun _ h => h) hc y.property
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩
    let e : H ≃ F := Equiv.ofBijective g hg
    let d : MetricSpace F := MetricSpace.induced e.symm e.symm.injective inferInstance
    refine ⟨d, ?_, ?_⟩
    · change TopologicalSpace.induced e.symm (inferInstance : TopologicalSpace H) =
        TopologicalSpace.induced j (inferInstance : TopologicalSpace X)
      rw [he.isInducing.eq_induced, induced_compose]
      congr 1
      funext y
      exact congrArg j (e.apply_symm_apply y)
    · intro x y
      change edist (e.symm (e x)) (e.symm (e y)) = edist x y
      rw [e.symm_apply_apply, e.symm_apply_apply]
