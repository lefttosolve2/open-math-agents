import OMAStatements.S_mo_380342
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_380342.main := by
  intro L r hr hL
  have hset : {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x-L| < r} = Set.Ioo 0 r ∪ Set.Ioo (L - r) L := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, Set.mem_union, min_lt_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, h | h⟩
      · rw [abs_of_pos h0] at h
        exact Or.inl ⟨h0, h⟩
      · rw [abs_of_neg (by linarith)] at h
        exact Or.inr ⟨by linarith, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · refine ⟨⟨h0, by linarith⟩, Or.inl ?_⟩
        rw [abs_of_pos h0]; exact h1
      · refine ⟨⟨by linarith, h1⟩, Or.inr ?_⟩
        rw [abs_of_neg (by linarith)]; linarith
  rw [hset, measure_union _ measurableSet_Ioo]
  · rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  · rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨h2, _⟩
    linarith

