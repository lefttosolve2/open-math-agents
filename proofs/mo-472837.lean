import OMAStatements.S_mo_472837
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_472837.main := by
  intro X Y _ _ _ _ _ _ _ _ B hB
  constructor
  · intro hm
    have ha : AnalyticSet (Prod.fst '' B)ᶜ := hm.compl.analyticSet
    rw [AnalyticSet] at ha
    rcases ha with h0 | ⟨g, hg, hrange⟩
    · exact ⟨∅, isClosed_empty, by rw [Set.image_empty, h0]⟩
    · refine ⟨{p : X × (ℕ → ℕ) | g p.2 = p.1}, ?_, ?_⟩
      · exact isClosed_eq (hg.comp continuous_snd) continuous_fst
      · rw [← hrange]
        ext x
        constructor
        · rintro ⟨⟨x', t⟩, hp, rfl⟩
          exact ⟨t, hp⟩
        · rintro ⟨t, rfl⟩
          exact ⟨(g t, t), rfl, rfl⟩
  · rintro ⟨C, hC, hCeq⟩
    have h1 : AnalyticSet (Prod.fst '' B) := hB.analyticSet.image_of_continuous continuous_fst
    have h2 : AnalyticSet (Prod.fst '' B)ᶜ := by
      rw [← hCeq]
      exact hC.analyticSet.image_of_continuous continuous_fst
    exact h1.measurableSet_of_compl h2
