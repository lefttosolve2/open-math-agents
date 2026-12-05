import OMAStatements.S_mo_214810
import Mathlib

/-!
Every piece of a partition of the unit sphere is contained in the unit sphere. An isometry sends
the unit sphere to a sphere of radius `1`, and spheres have volume zero. So both unions in the
definition of a paradoxical family have volume zero, and their volumes cannot differ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_214810.main := by
  intro X b k s
  rintro ⟨-, f, -, -, hne⟩
  have key : ∀ j : Bool,
      MeasureTheory.volume (⋃ i, f j i '' (X (s i)).piece (b (s i))) = 0 := by
    intro j
    refine MeasureTheory.measure_iUnion_null fun i => ?_
    refine MeasureTheory.measure_mono_null (t := Metric.sphere (f j i 0) 1) ?_
      (MeasureTheory.Measure.addHaar_sphere _ _ _)
    have hsub : (X (s i)).piece (b (s i)) ⊆ Metric.sphere (0 : OMA.S_mo_214810.E) 1 := by
      intro x hx
      have hx' : x ∈ (X (s i)).piece false ∪ (X (s i)).piece true := by
        cases hb : b (s i)
        · rw [hb] at hx
          exact Or.inl hx
        · rw [hb] at hx
          exact Or.inr hx
      rw [(X (s i)).cover] at hx'
      exact hx'
    rw [← IsometryEquiv.image_sphere]
    exact Set.image_mono hsub
  exact hne ((key false).trans (key true).symm)
