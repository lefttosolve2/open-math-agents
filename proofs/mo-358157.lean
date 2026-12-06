import OMAStatements.S_mo_358157
theorem OMA.solution : type_of% @OMA.S_mo_358157.main := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ i hc hinj
  have hK : ∀ s : Set X, IsClosed s → MeasurableSet (i '' s) := by
    intro s hs
    have : i '' s = ⋃ n, i '' (s ∩ compactCovering X n) := by
      rw [← Set.image_iUnion, ← Set.inter_iUnion, iUnion_compactCovering, Set.inter_univ]
    rw [this]
    refine MeasurableSet.iUnion fun n => IsClosed.measurableSet ?_
    exact (((isCompact_compactCovering X n).inter_left hs).image hc).isClosed
  have hrange : MeasurableSet (Set.range i) := by
    rw [← Set.image_univ]; exact hK _ isClosed_univ
  have hemb : MeasurableEmbedding i := by
    refine ⟨hinj, ?_, ?_⟩
    · exact hc.measurable
    · intro s hs
      have hb : (inferInstance : MeasurableSpace X) = borel X := BorelSpace.measurable_eq
      have hs' : @MeasurableSet X (borel X) s := by rw [← hb]; exact hs
      obtain ⟨m', hm'⟩ : ∃ m' : MeasurableSpace X, ∀ t, @MeasurableSet X m' t ↔ MeasurableSet (i '' t) := by
        refine ⟨{ MeasurableSet' := fun s => MeasurableSet (i '' s)
                  measurableSet_empty := by simp
                  measurableSet_compl := ?_
                  measurableSet_iUnion := ?_ }, fun t => Iff.rfl⟩
        · intro t ht
          have : i '' tᶜ = Set.range i \ i '' t := by
            rw [Set.image_compl_eq_range_diff_image hinj]
          show MeasurableSet (i '' tᶜ)
          rw [this]; exact hrange.diff ht
        · intro f hf
          show MeasurableSet (i '' ⋃ n, f n)
          rw [Set.image_iUnion]; exact MeasurableSet.iUnion hf
      have hle : (borel X) ≤ m' := by
        rw [borel_eq_generateFrom_isClosed]
        exact MeasurableSpace.generateFrom_le fun t ht => (hm' t).2 (hK t ht)
      exact (hm' s).1 (hle s hs')
  refine ⟨hemb, ?_⟩
  refine ⟨hemb.equivRange, ?_⟩
  intro x
  rw [hemb.equivRange_apply]
