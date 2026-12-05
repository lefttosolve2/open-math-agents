import OMAStatements.S_mo_472837
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_472837.main := by
  intro X Y _ _ _ _ _ _ _ _ B hB
  constructor
  · intro h
    have hA : AnalyticSet (Prod.fst '' B)ᶜ := h.compl.analyticSet
    rw [AnalyticSet] at hA
    rcases hA with h0 | ⟨f, hf, hr⟩
    · exact ⟨∅, isClosed_empty, by simp [h0]⟩
    · refine ⟨{p | f p.2 = p.1}, isClosed_eq (hf.comp continuous_snd) continuous_fst, ?_⟩
      rw [← hr]
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.2, hp⟩
      · rintro ⟨n, rfl⟩
        exact ⟨(f n, n), rfl, rfl⟩
  · rintro ⟨C, hC, hCe⟩
    have h1 : AnalyticSet (Prod.fst '' B) :=
      (hB.analyticSet).image_of_continuous continuous_fst
    have h2 : AnalyticSet (Prod.fst '' C) :=
      hC.analyticSet.image_of_continuous continuous_fst
    rw [hCe] at h2
    exact h1.measurableSet_of_compl h2
