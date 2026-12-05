import OMAStatements.S_mo_472837

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_472837.main := by
  intro X Y _ _ _ _ _ _ _ _ B hB
  have hA : AnalyticSet (Prod.fst '' B) :=
    (MeasurableSet.analyticSet hB).image_of_continuous continuous_fst
  constructor
  · intro h
    have hc : AnalyticSet (Prod.fst '' B)ᶜ := MeasurableSet.analyticSet h.compl
    rcases (by rw [AnalyticSet] at hc; exact hc) with h0 | ⟨f, hf, hr⟩
    · exact ⟨∅, isClosed_empty, by rw [h0]; simp⟩
    · refine ⟨{p | f p.2 = p.1}, isClosed_eq (hf.comp continuous_snd) continuous_fst, ?_⟩
      rw [← hr]
      ext x
      simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_range, Prod.exists]
      constructor
      · rintro ⟨a, b, h1, rfl⟩; exact ⟨b, h1⟩
      · rintro ⟨b, h1⟩; exact ⟨x, b, h1, rfl⟩
  · rintro ⟨C, hC, hCe⟩
    apply hA.measurableSet_of_compl
    rw [← hCe]
    exact hC.analyticSet.image_of_continuous continuous_fst
