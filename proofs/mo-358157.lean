import OMAStatements.S_mo_358157
universe u v
open OMA.S_mo_358157
namespace OMAAux_S_mo_358157

theorem main_aux : ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [SigmaCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (i : X → Y), Continuous i → Function.Injective i →
      MeasurableEmbedding i ∧ ∃ e : X ≃ᵐ Set.range i, ∀ x, (e x : Y) = i x  := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ i hc hi
  have hr : ∀ C : Set X, IsClosed C → MeasurableSet (i '' C) := by
    intro C hC
    have e : i '' C = ⋃ n, i '' (compactCovering X n ∩ C) := by
      rw [← Set.image_iUnion, ← Set.iUnion_inter, iUnion_compactCovering, Set.univ_inter]
    rw [e]
    exact MeasurableSet.iUnion fun n =>
      (((isCompact_compactCovering X n).inter_right hC).image hc).isClosed.measurableSet
  have img : ∀ s : Set X, MeasurableSet s → MeasurableSet (i '' s) := by
    intro s hs
    refine MeasurableSpace.induction_on_inter (C := fun s _ => MeasurableSet (i '' s))
      (s := {s : Set X | IsClosed s}) ?_ ?_ ?_ ?_ ?_ ?_ s hs
    · rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]
    · exact fun a ha b hb _ => ha.inter hb
    · rw [Set.image_empty]
      exact MeasurableSet.empty
    · exact fun t ht => hr t ht
    · intro t _ ht
      rw [Set.compl_eq_univ_sdiff, Set.image_sdiff hi]
      exact (hr _ isClosed_univ).diff ht
    · intro g _ _ h
      rw [Set.image_iUnion]
      exact MeasurableSet.iUnion h
  have emb : MeasurableEmbedding i := ⟨hi, hc.measurable, fun {s} hs => img s hs⟩
  exact ⟨emb, emb.equivRange, fun x => by simp [MeasurableEmbedding.equivRange_apply]⟩
end OMAAux_S_mo_358157

theorem OMA.solution : type_of% @OMA.S_mo_358157.main := by exact @OMAAux_S_mo_358157.main_aux
