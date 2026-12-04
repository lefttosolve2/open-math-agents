import OMAStatements.S_mo_358157

open Set

theorem OMA.solution : type_of% @OMA.S_mo_358157.main := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ i hi hinj
  have closed_image (s : Set X) (hs : IsClosed s) : MeasurableSet (i '' s) := by
    have hcompact : IsSigmaCompact s :=
      isSigmaCompact_univ.of_isClosed_subset hs (subset_univ s)
    obtain ⟨K, hK, hcover⟩ := hcompact.image hi
    rw [← hcover]
    exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet
  have range_measurable : MeasurableSet (range i) := by
    simpa only [image_univ] using closed_image univ isClosed_univ
  have embedding : MeasurableEmbedding i := by
    refine ⟨hinj, hi.measurable, ?_⟩
    intro s hs
    rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed] at hs
    change MeasurableSpace.GenerateMeasurable {t : Set X | IsClosed t} s at hs
    induction hs with
    | basic t ht => exact closed_image t ht
    | empty => simp
    | compl t _ ih =>
        rw [image_compl_eq_range_sdiff_image hinj]
        exact range_measurable.diff ih
    | iUnion f _ ih =>
        rw [image_iUnion]
        exact MeasurableSet.iUnion ih
  refine ⟨embedding, embedding.equivRange, ?_⟩
  intro x
  simp only [MeasurableEmbedding.equivRange_apply]
