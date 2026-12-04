import OMAStatements.S_mo_472837

namespace OMA.X_mo_472837
open MeasureTheory Set

theorem analytic_iff_proj {X : Type*} [TopologicalSpace X] [PolishSpace X] (s : Set X) :
    AnalyticSet s ↔ ∃ C : Set (X × (ℕ → ℕ)), IsClosed C ∧ Prod.fst '' C = s := by
  constructor
  · intro h
    rw [AnalyticSet] at h
    rcases h with rfl | ⟨f, hf, rfl⟩
    · exact ⟨∅, isClosed_empty, image_empty _⟩
    · refine ⟨{p | p.1 = f p.2}, isClosed_eq continuous_fst (hf.comp continuous_snd), ?_⟩
      ext x
      simp only [mem_image, mem_setOf_eq, Prod.exists, exists_eq_right, mem_range]
      constructor
      · rintro ⟨a, b, h, rfl⟩; exact ⟨b, h.symm⟩
      · rintro ⟨b, rfl⟩; exact ⟨f b, b, rfl, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    exact hC.analyticSet.image_of_continuous continuous_fst

end OMA.X_mo_472837

open MeasureTheory Set OMA.X_mo_472837 in
theorem OMA.solution : type_of% @OMA.S_mo_472837.main := by
  intro X Y _ _ _ _ _ _ _ _ B hB
  constructor
  · intro h
    exact (analytic_iff_proj _).1 h.compl.analyticSet
  · intro h
    have h1 : AnalyticSet (Prod.fst '' B) := hB.analyticSet.image_of_continuous continuous_fst
    exact h1.measurableSet_of_compl ((analytic_iff_proj _).2 h)
