import OMAStatements.S_mo_214810
import Mathlib

open OMA.S_mo_214810 Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_214810.main := by
  intro X b k s h
  obtain ⟨_, f, _, _, hne⟩ := h
  have piece_subset (n : ℕ) (j : Bool) : (X n).piece j ⊆ unitSphere := by
    rw [← (X n).cover]
    cases j
    · exact subset_union_left
    · exact subset_union_right
  have union_null (j : Bool) :
      volume (⋃ i, f j i '' (X (s i)).piece (b (s i))) = 0 := by
    refine measure_iUnion_null fun i => ?_
    have image_subset : f j i '' (X (s i)).piece (b (s i)) ⊆
        Metric.sphere (f j i 0) 1 := by
      rw [← (f j i).image_sphere]
      exact image_mono (piece_subset (s i) (b (s i)))
    exact measure_mono_null image_subset (Measure.addHaar_sphere volume _ _)
  exact hne ((union_null false).trans (union_null true).symm)
